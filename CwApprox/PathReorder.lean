import CwApprox.Interval
import CwApprox.Chain

/-!
# Lemma 5.1 on one path: the block shuffle

The side subtrees of a path are given as a list `Fs` (from the bottom).  We split them into
blocks (maximal runs on one side of the cut), keep in place the first and the last block and
every block containing a side subtree whose edge changes the record, and reorder each interval
of the remaining blocks by Claim 5.2 (see `Interval.lean`).  The new order is a stable sort of
the positions by a key: `M β` for a kept block `β`, and `M p + mv` for a block of the interval
after the kept block `p`.
-/

open Finset

namespace CwApprox

/-! ### Blocks -/

/-- Block numbers: a position with the same side as its predecessor stays in the same block. -/
def blkF (sd : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if sd (t + 1) = sd t then blkF sd t else blkF sd t + 1

section Blocks

variable {sd : ℕ → Bool}

lemma blkF_succ (t : ℕ) :
    blkF sd (t + 1) = blkF sd t + (if sd (t + 1) = sd t then 0 else 1) := by
  show (if sd (t + 1) = sd t then blkF sd t else blkF sd t + 1) = _
  split_ifs <;> rfl

lemma blkF_le_succ (t : ℕ) : blkF sd t ≤ blkF sd (t + 1) := by
  rw [blkF_succ]; omega

lemma blkF_succ_le (t : ℕ) : blkF sd (t + 1) ≤ blkF sd t + 1 := by
  rw [blkF_succ]; split_ifs <;> omega

lemma blkF_zero : blkF sd 0 = 1 := rfl

lemma blkF_mono {x y : ℕ} (h : x ≤ y) : blkF sd x ≤ blkF sd y := by
  induction y with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact le_rfl
  | succ y ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (blkF_le_succ y)
    · exact le_rfl

lemma blkF_pos (t : ℕ) : 1 ≤ blkF sd t :=
  (blkF_zero (sd := sd)).symm.le.trans (blkF_mono (Nat.zero_le t))

lemma blkF_eq_iff {x y : ℕ} (h : x ≤ y) :
    blkF sd x = blkF sd y ↔ ∀ z, x ≤ z → z < y → sd (z + 1) = sd z := by
  induction y with
  | zero =>
    obtain rfl : x = 0 := by omega
    simp
  | succ y ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have ih' := ih (by omega)
      have hm := blkF_mono (sd := sd) (show x ≤ y by omega)
      rw [blkF_succ]
      split_ifs with hs
      · rw [add_zero, ih']
        constructor
        · intro hall z hz hzy
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hzy) with h1 | rfl
          · exact hall z hz h1
          · exact hs
        · intro hall z hz hzy
          exact hall z hz (by omega)
      · constructor
        · intro he; omega
        · intro hall
          exact absurd (hall y (by omega) (by omega)) hs
    · simp only [true_iff]
      intro z h1 h2
      omega

lemma blkF_const {x y : ℕ} (hxy : x ≤ y) (hs : ∀ z, x ≤ z → z ≤ y → sd z = sd x) :
    blkF sd x = blkF sd y := by
  rw [blkF_eq_iff hxy]
  intro z hz hzy
  rw [hs (z + 1) (by omega) (by omega), hs z hz (by omega)]

lemma blkF_same_of_le {x y : ℕ} (hxy : x ≤ y) (he : blkF sd x = blkF sd y) : sd x = sd y := by
  rw [blkF_eq_iff hxy] at he
  have key : ∀ d, x + d ≤ y → sd (x + d) = sd x := by
    intro d
    induction d with
    | zero => intro; rfl
    | succ d ih =>
      intro hd
      rw [← add_assoc, he (x + d) (by omega) (by omega), ih (by omega)]
  have := key (y - x) (by omega)
  rw [show x + (y - x) = y by omega] at this
  exact this.symm

lemma blkF_same {x y : ℕ} (he : blkF sd x = blkF sd y) : sd x = sd y := by
  rcases le_total x y with h | h
  · exact blkF_same_of_le h he
  · exact (blkF_same_of_le h he.symm).symm

lemma blkF_surj (t : ℕ) {β : ℕ} (h1 : 1 ≤ β) (h2 : β ≤ blkF sd t) :
    ∃ z ≤ t, blkF sd z = β := by
  induction t with
  | zero => exact ⟨0, le_rfl, by rw [blkF_zero] at h2 ⊢; omega⟩
  | succ t ih =>
    by_cases hb : β ≤ blkF sd t
    · obtain ⟨z, hz, hzb⟩ := ih hb
      exact ⟨z, by omega, hzb⟩
    · have := blkF_succ_le (sd := sd) t
      exact ⟨t + 1, le_rfl, by omega⟩

end Blocks

/-! ### Small arithmetic and list facts -/

lemma mul_add_lt_iff {M a b c d : ℕ} (hb : b < M) (hd : d < M) :
    M * a + b < M * c + d ↔ a < c ∨ (a = c ∧ b < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a c with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : M * (c + 1) ≤ M * a := Nat.mul_le_mul_left M h1
      rw [mul_add, mul_one] at this
      omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · have : M * (a + 1) ≤ M * c := Nat.mul_le_mul_left M h1
      rw [mul_add, mul_one] at this
      omega
    · omega

lemma mul_add_eq_iff {M a b c d : ℕ} (hb : b < M) (hd : d < M) :
    M * a + b = M * c + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := (mul_add_lt_iff (a := a) (c := c) hb hd).not.1 (by omega)
    have h2 := (mul_add_lt_iff (a := c) (c := a) hd hb).not.1 (by omega)
    push Not at h1 h2
    have hac : a = c := le_antisymm h2.1 h1.1
    subst hac
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma map_range_getD {α : Type*} (Fs : List α) (d : α) {T : ℕ} (hT : T ≤ Fs.length) :
    (List.range T).map (fun t => Fs.getD t d) = Fs.take T := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1 h2 ⊢
    rw [List.getElem?_eq_getElem (by omega)]
    simp

lemma map_range_getD_length {α : Type*} (Fs : List α) (d : α) :
    (List.range Fs.length).map (fun t => Fs.getD t d) = Fs := by
  rw [map_range_getD Fs d le_rfl, List.take_length]

lemma range_split3 {j i m : ℕ} (h : j + i ≤ m) :
    List.range m = List.range j ++ List.range' j i ++ List.range' (j + i) (m - j - i) := by
  rw [List.range_eq_range', List.range_eq_range']
  have e1 : List.range' 0 j ++ List.range' j i = List.range' 0 (j + i) := by
    simpa using (List.range'_append_1 (s := 0) (m := j) (n := i))
  have e2 : List.range' 0 (j + i) ++ List.range' (j + i) (m - j - i) = List.range' 0 m := by
    have := List.range'_append_1 (s := 0) (m := j + i) (n := m - j - i)
    simp only [zero_add] at this
    rw [this]
    congr 1
    omega
  rw [e1, e2]

lemma range_split2 {j m : ℕ} (h : j ≤ m) :
    List.range m = List.range j ++ List.range' j (m - j) := by
  have := range_split3 (j := j) (i := m - j) (m := m) (by omega)
  rw [this, show m - j - (m - j) = 0 by omega]
  simp [show j + (m - j) = m by omega]

/-! ### The data of a path -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path: the cut `X`, the lower cluster `D` and the side subtrees `Fs` from the bottom. -/
structure PR (V : Type*) where
  X : Finset V
  D : Finset V
  Fs : List (Finset V)

namespace PR

variable (P : PR V)

/-- The number of side subtrees. -/
def m : ℕ := P.Fs.length
/-- The side subtree at a position. -/
def F (t : ℕ) : Finset V := P.Fs.getD t ∅
/-- The side of a position (`true` for `X`). -/
def sd (t : ℕ) : Bool := decide (P.F t ⊆ P.X)
/-- The block of a position. -/
def blk (t : ℕ) : ℕ := blkF P.sd t
/-- The path as a `PathFn`. -/
def π : PathFn V := ⟨P.D, P.F, P.sd, P.blk⟩
/-- The number of blocks. -/
def nbk : ℕ := P.blk (P.m - 1)
/-- The first position of block `β`. -/
def st (β : ℕ) : ℕ := ((range P.m).filter fun t => P.blk t < β).card
/-- The multiplier separating the keys of different intervals. -/
def M : ℕ := 2 * P.nbk + 4

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge from the path cluster at `t` to the one at `t + 1` changes the record. -/
noncomputable def rc (t : ℕ) : Prop :=
  (recF G P.X (P.π.pc t), recD G P.X (P.π.pc t)) ≠
    (recF G P.X (P.π.pc (t + 1)), recD G P.X (P.π.pc (t + 1)))

noncomputable instance : DecidablePred (P.rc G) := fun t => by unfold rc; infer_instance

/-- The number of record changes along the path. -/
noncomputable def RC : ℕ := ((range P.m).filter (P.rc G)).card

/-- The kept blocks: the first, the last, and those containing a record change. -/
noncomputable def keptSet : Finset ℕ := insert 1 (insert P.nbk (((range P.m).filter (P.rc G)).image P.blk))

/-- The last kept block at or before `β`. -/
noncomputable def pk (β : ℕ) : ℕ := ((P.keptSet G).filter (· ≤ β)).sup id

/-- The first kept block at or after `β`. -/
noncomputable def nk (β : ℕ) : ℕ :=
  if h : ((P.keptSet G).filter (β ≤ ·)).Nonempty then ((P.keptSet G).filter (β ≤ ·)).min' h
  else β

/-- The interval of a non-kept block `β`: positions `[t0 β, t1 β)`, blocks `pk β + 1, …`. -/
noncomputable def t0 (β : ℕ) : ℕ := P.st (P.pk G β + 1)
noncomputable def t1 (β : ℕ) : ℕ := P.st (P.nk G β)
noncomputable def nI (β : ℕ) : ℕ := P.nk G β - P.pk G β - 1

/-- The move number of a block in its interval. -/
noncomputable def mvB (β : ℕ) : ℕ := Iv.mvI P.π (P.t0 G β) (P.t1 G β) (P.pk G β) (P.nI G β) P.X G β

/-- The offset of a position within the keys of its interval. -/
noncomputable def off (t : ℕ) : ℕ := if P.blk t ∈ P.keptSet G then 0 else P.mvB G (P.blk t)

/-- The sorting key of a position. -/
noncomputable def key (t : ℕ) : ℕ := P.M * P.pk G (P.blk t) + P.off G t

/-- The new order of the positions. -/
noncomputable def ord : List ℕ := sortK (P.key G) (P.M * P.nbk) (List.range P.m)

/-- The new order of the side subtrees. -/
noncomputable def newFs : List (Finset V) := (P.ord G).map P.F

/-- The hypotheses on a path. -/
structure Hyp (k : ℕ) : Prop where
  ne : P.Fs ≠ []
  nonempty : ∀ F ∈ P.Fs, F.Nonempty
  side : ∀ F ∈ P.Fs, F ⊆ P.X ∨ F ⊆ P.Xᶜ
  width : ∀ T ≤ P.m, outCompl G (P.π.pc T) ≤ k

variable {P G}

/-! #### Basic facts -/

omit [Fintype V] [DecidableEq V] in
lemma F_mem {t : ℕ} (ht : t < P.m) : P.F t ∈ P.Fs := by
  unfold F
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem _

omit [Fintype V] in
lemma sd_true_iff {t : ℕ} : P.sd t = true ↔ P.F t ⊆ P.X := by
  unfold sd; simp

omit [Fintype V] in
lemma blk_mono {x y : ℕ} (h : x ≤ y) : P.blk x ≤ P.blk y := blkF_mono h

omit [Fintype V] in
lemma blk_pos (t : ℕ) : 1 ≤ P.blk t := blkF_pos t

omit [Fintype V] in
lemma blk_same {x y : ℕ} (h : P.blk x = P.blk y) : P.sd x = P.sd y := blkF_same h

omit [Fintype V] in
lemma lt_st_iff {t β : ℕ} (ht : t < P.m) : t < P.st β ↔ P.blk t < β := by
  unfold st
  constructor
  · intro hlt
    by_contra hb
    push Not at hb
    have : ((range P.m).filter fun z => P.blk z < β) ⊆ range t := by
      intro z hz
      rw [mem_filter, mem_range] at hz
      rw [mem_range]
      by_contra hzt
      push Not at hzt
      have := P.blk_mono hzt
      omega
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro hb
    have : range (t + 1) ⊆ ((range P.m).filter fun z => P.blk z < β) := by
      intro z hz
      rw [mem_range] at hz
      rw [mem_filter, mem_range]
      exact ⟨by omega, lt_of_le_of_lt (P.blk_mono (by omega)) hb⟩
    have := card_le_card this
    rw [card_range] at this
    omega

omit [Fintype V] in
lemma st_le (β : ℕ) : P.st β ≤ P.m := by
  unfold st
  exact (card_filter_le _ _).trans (card_range _).le

namespace Hyp

variable {k : ℕ} (h : P.Hyp G k)
include h

lemma m_pos : 0 < P.m := by
  unfold m
  exact List.length_pos_of_ne_nil h.ne

lemma sd_false_sub {t : ℕ} (ht : t < P.m) (hs : P.sd t = false) : P.F t ⊆ P.Xᶜ := by
  rcases h.side _ (F_mem ht) with h1 | h1
  · rw [← sd_true_iff] at h1; rw [h1] at hs; exact absurd hs (by simp)
  · exact h1

lemma blk_le_nbk {t : ℕ} (ht : t < P.m) : P.blk t ≤ P.nbk :=
  P.blk_mono (by omega)

lemma exists_pos {β : ℕ} (h1 : 1 ≤ β) (h2 : β ≤ P.nbk) : ∃ t < P.m, P.blk t = β := by
  have hm := h.m_pos
  obtain ⟨z, hz, hzb⟩ := blkF_surj (sd := P.sd) (P.m - 1) h1 h2
  exact ⟨z, by omega, hzb⟩

end Hyp

/-! #### Kept blocks -/

lemma one_mem_kept : 1 ∈ P.keptSet G := mem_insert_self _ _

lemma nbk_mem_kept : P.nbk ∈ P.keptSet G := mem_insert_of_mem (mem_insert_self _ _)

lemma kept_of_rc {t : ℕ} (ht : t < P.m) (hr : P.rc G t) : P.blk t ∈ P.keptSet G :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨t, mem_filter.2 ⟨mem_range.2 ht, hr⟩, rfl⟩))

lemma card_kept_le : (P.keptSet G).card ≤ P.RC G + 2 := by
  unfold keptSet RC
  refine (card_insert_le _ _).trans ?_
  have := card_insert_le P.nbk (((range P.m).filter (P.rc G)).image P.blk)
  have := card_image_le (s := (range P.m).filter (P.rc G)) (f := P.blk)
  omega

lemma Hyp.kept_bounds {k : ℕ} (h : P.Hyp G k) {b : ℕ} (hb : b ∈ P.keptSet G) :
    1 ≤ b ∧ b ≤ P.nbk := by
  have hm := h.m_pos
  unfold keptSet at hb
  rcases mem_insert.1 hb with rfl | hb
  · exact ⟨le_rfl, P.blk_pos _⟩
  rcases mem_insert.1 hb with rfl | hb
  · exact ⟨P.blk_pos _, le_rfl⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
  rw [mem_filter, mem_range] at ht
  exact ⟨P.blk_pos _, h.blk_le_nbk ht.1⟩

lemma pk_spec {β : ℕ} (hβ : 1 ≤ β) :
    P.pk G β ∈ P.keptSet G ∧ P.pk G β ≤ β ∧ ∀ b ∈ P.keptSet G, b ≤ β → b ≤ P.pk G β := by
  have hne : ((P.keptSet G).filter (· ≤ β)).Nonempty :=
    ⟨1, mem_filter.2 ⟨one_mem_kept, hβ⟩⟩
  obtain ⟨x, hx, hxs⟩ := exists_mem_eq_sup _ hne id
  have hpk : P.pk G β = x := hxs
  rw [mem_filter] at hx
  refine ⟨hpk ▸ hx.1, hpk ▸ hx.2, fun b hb hbβ => ?_⟩
  exact le_sup (f := id) (mem_filter.2 ⟨hb, hbβ⟩)

lemma pk_of_mem {β : ℕ} (hβ : β ∈ P.keptSet G) (h1 : 1 ≤ β) : P.pk G β = β := by
  obtain ⟨-, h2, h3⟩ := pk_spec (P := P) (G := G) h1
  exact le_antisymm h2 (h3 β hβ le_rfl)

lemma pk_mono {β β' : ℕ} (h1 : 1 ≤ β) (h : β ≤ β') : P.pk G β ≤ P.pk G β' := by
  obtain ⟨hm, hle, -⟩ := pk_spec (P := P) (G := G) h1
  exact (pk_spec (P := P) (G := G) (by omega)).2.2 _ hm (by omega)

lemma Hyp.nk_spec {k : ℕ} (_h : P.Hyp G k) {β : ℕ} (hβ : β ≤ P.nbk) :
    P.nk G β ∈ P.keptSet G ∧ β ≤ P.nk G β ∧ ∀ b ∈ P.keptSet G, β ≤ b → P.nk G β ≤ b := by
  have hne : ((P.keptSet G).filter (β ≤ ·)).Nonempty :=
    ⟨P.nbk, mem_filter.2 ⟨nbk_mem_kept, hβ⟩⟩
  have e : P.nk G β = ((P.keptSet G).filter (β ≤ ·)).min' hne := by
    unfold nk; rw [dite_eq_left hne]
  have hmem := min'_mem _ hne
  rw [mem_filter] at hmem
  rw [e]
  exact ⟨hmem.1, hmem.2, fun b hb hβb => min'_le _ _ (mem_filter.2 ⟨hb, hβb⟩)⟩

lemma Hyp.nk_of_gt {k : ℕ} (h : P.Hyp G k) {β : ℕ} (hβ : P.nbk < β) : P.nk G β = β := by
  unfold nk
  rw [dite_eq_right]
  rintro ⟨b, hb⟩
  rw [mem_filter] at hb
  have := (h.kept_bounds hb.1).2
  omega

lemma Hyp.nk_of_mem {k : ℕ} (h : P.Hyp G k) {β : ℕ} (hβ : β ∈ P.keptSet G) : P.nk G β = β := by
  have hb := h.kept_bounds hβ
  obtain ⟨-, h2, h3⟩ := h.nk_spec hb.2
  exact le_antisymm (h3 β hβ le_rfl) h2

/-- A non-kept block lies strictly between two kept blocks, and all blocks strictly between
them are non-kept with the same neighbours. -/
lemma Hyp.interval_of_not_kept {k : ℕ} (h : P.Hyp G k) {β : ℕ} (h1 : 1 ≤ β) (h2 : β ≤ P.nbk)
    (hβ : β ∉ P.keptSet G) :
    P.pk G β < β ∧ β < P.nk G β ∧ ∀ β', P.pk G β < β' → β' < P.nk G β →
      β' ∉ P.keptSet G ∧ P.pk G β' = P.pk G β ∧ P.nk G β' = P.nk G β := by
  obtain ⟨hpm, hpl, hpmax⟩ := pk_spec (P := P) (G := G) h1
  obtain ⟨hnm, hnl, hnmin⟩ := h.nk_spec h2
  have hpβ : P.pk G β < β := lt_of_le_of_ne hpl (fun e => hβ (e ▸ hpm))
  have hnβ : β < P.nk G β := lt_of_le_of_ne hnl (fun e => hβ (e ▸ hnm))
  refine ⟨hpβ, hnβ, fun β' hb1 hb2 => ?_⟩
  have hb'k : β' ∉ P.keptSet G := by
    intro hk
    rcases le_total β' β with hle | hle
    · have := hpmax β' hk hle; omega
    · have := hnmin β' hk hle; omega
  have hβ'n : β' ≤ P.nbk := by have := (h.kept_bounds hnm).2; omega
  obtain ⟨hpm', hpl', hpmax'⟩ := pk_spec (P := P) (G := G) (show 1 ≤ β' by omega)
  obtain ⟨hnm', hnl', hnmin'⟩ := h.nk_spec hβ'n
  refine ⟨hb'k, le_antisymm ?_ (hpmax' _ hpm (by omega)), le_antisymm (hnmin' _ hnm (by omega)) ?_⟩
  · have hlt : P.pk G β' < β' := lt_of_le_of_ne hpl' (fun e => hb'k (e ▸ hpm'))
    by_contra hgt
    push Not at hgt
    rcases le_total (P.pk G β') β with hle | hle
    · have := hpmax _ hpm' hle; omega
    · have := hnmin _ hpm' hle; omega
  · have hlt : β' < P.nk G β' := lt_of_le_of_ne hnl' (fun e => hb'k (e ▸ hnm'))
    by_contra hgt
    push Not at hgt
    rcases le_total (P.nk G β') β with hle | hle
    · have := hpmax _ hnm' hle; omega
    · have := hnmin _ hnm' hle; omega

/-! #### Intervals -/

namespace Hyp

variable {k : ℕ} (h : P.Hyp G k)
include h

lemma mem_interval_iff {β t : ℕ} (ht : t < P.m) :
    (P.t0 G β ≤ t ∧ t < P.t1 G β) ↔ (P.pk G β < P.blk t ∧ P.blk t < P.nk G β) := by
  unfold t0 t1
  rw [← not_lt, lt_st_iff ht, lt_st_iff ht]
  omega

lemma rec_const {β : ℕ} (h1 : 1 ≤ β) (h2 : β ≤ P.nbk) (hβ : β ∉ P.keptSet G) :
    ∀ T, P.t0 G β ≤ T → T ≤ P.t1 G β →
      (recF G P.X (P.π.pc (P.t0 G β)), recD G P.X (P.π.pc (P.t0 G β))) =
        (recF G P.X (P.π.pc T), recD G P.X (P.π.pc T)) := by
  obtain ⟨hp, hn, hall⟩ := h.interval_of_not_kept h1 h2 hβ
  intro T hT1 hT2
  induction T with
  | zero =>
    have e : P.t0 G β = 0 := by omega
    rw [e]
  | succ T ih =>
    have ht1 : P.t1 G β ≤ P.m := P.st_le (P.nk G β)
    rcases Nat.lt_or_eq_of_le hT1 with hlt | heq
    · have hT : T < P.m := by omega
      rw [ih (by omega) (by omega)]
      have hI := (h.mem_interval_iff (β := β) hT).1 ⟨by omega, by omega⟩
      have hnk := (hall (P.blk T) hI.1 hI.2).1
      by_contra hne
      exact hnk (kept_of_rc hT hne)
    · rw [heq]

lemma iv_hyp {β : ℕ} (h1 : 1 ≤ β) (h2 : β ≤ P.nbk) (hβ : β ∉ P.keptSet G) :
    Iv.Hyp P.π (P.t0 G β) (P.t1 G β) (P.pk G β) (P.nI G β) P.X G k := by
  obtain ⟨hp, hn, hall⟩ := h.interval_of_not_kept h1 h2 hβ
  have hnb := (h.kept_bounds (h.nk_spec h2).1).2
  have ht1 : P.t1 G β ≤ P.m := P.st_le (P.nk G β)
  have hIco : ∀ t ∈ Ico (P.t0 G β) (P.t1 G β), t < P.m ∧
      P.pk G β < P.blk t ∧ P.blk t < P.nk G β := by
    intro t ht
    rw [mem_Ico] at ht
    have htm : t < P.m := by omega
    exact ⟨htm, (h.mem_interval_iff (β := β) htm).1 ht⟩
  have hrc := h.rec_const h1 h2 hβ
  have hlt : P.t0 G β < P.t1 G β := by
    obtain ⟨t, ht, hbt⟩ := h.exists_pos h1 h2
    have := (h.mem_interval_iff (β := β) ht).2 ⟨hbt ▸ hp, hbt ▸ hn⟩
    omega
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact (hIco t ht).2.1
  · intro t ht
    show P.blk t ≤ P.pk G β + P.nI G β
    have := (hIco t ht).2.2; unfold nI; omega
  · intro t _ t' _ htt'; exact P.blk_mono htt'
  · intro s hs1 hsn
    unfold nI at hsn
    obtain ⟨t, ht, hbt⟩ := h.exists_pos (β := P.pk G β + s) (by omega) (by omega)
    exact ⟨t, mem_Ico.2 ((h.mem_interval_iff (β := β) ht).2 ⟨by omega, by omega⟩), hbt⟩
  · intro t _ t' _ hb; exact P.blk_same hb
  · intro t _ hs; exact sd_true_iff.1 hs
  · intro t ht hs; exact h.sd_false_sub (hIco t ht).1 hs
  · have := hrc (P.t1 G β) hlt.le le_rfl
    exact (Prod.mk.inj this).1
  · have := hrc (P.t1 G β) hlt.le le_rfl
    exact (Prod.mk.inj this).2
  · intro T _ hT
    exact h.width T (by omega)

/-! #### Keys -/

lemma pos_interval {t : ℕ} (ht : t < P.m) (hk : P.blk t ∉ P.keptSet G) :
    t ∈ Ico (P.t0 G (P.blk t)) (P.t1 G (P.blk t)) ∧
      Iv.Hyp P.π (P.t0 G (P.blk t)) (P.t1 G (P.blk t)) (P.pk G (P.blk t)) (P.nI G (P.blk t))
        P.X G k := by
  have h1 := P.blk_pos t
  have h2 := h.blk_le_nbk ht
  obtain ⟨hp, hn, -⟩ := h.interval_of_not_kept h1 h2 hk
  exact ⟨mem_Ico.2 ((h.mem_interval_iff ht).2 ⟨hp, hn⟩), h.iv_hyp h1 h2 hk⟩

lemma mvB_range {t : ℕ} (ht : t < P.m) (hk : P.blk t ∉ P.keptSet G) :
    1 ≤ P.mvB G (P.blk t) ∧ P.mvB G (P.blk t) < P.M := by
  obtain ⟨hI, hH⟩ := h.pos_interval ht hk
  have hr : 1 ≤ P.mvB G (P.blk t) ∧ P.mvB G (P.blk t) ≤ 2 * P.nI G (P.blk t) + 3 :=
    hH.mvI_range hI
  have hnb := (h.kept_bounds (h.nk_spec (h.blk_le_nbk ht)).1).2
  have hpk := (h.kept_bounds (pk_spec (P := P) (G := G) (P.blk_pos t)).1).1
  have : P.nI G (P.blk t) ≤ P.nbk := by unfold nI; omega
  unfold M
  omega

lemma off_lt {t : ℕ} (ht : t < P.m) : P.off G t < P.M := by
  unfold off
  split_ifs with hk
  · unfold M; omega
  · exact (h.mvB_range ht hk).2

lemma off_pos {t : ℕ} (ht : t < P.m) (hk : P.blk t ∉ P.keptSet G) : 1 ≤ P.off G t := by
  unfold off
  rw [ite_eq_right hk]
  exact (h.mvB_range ht hk).1

lemma off_zero {t : ℕ} (hk : P.blk t ∈ P.keptSet G) : P.off G t = 0 := by
  unfold off
  rw [ite_eq_left hk]

lemma pk_blk_of_kept {t : ℕ} (hk : P.blk t ∈ P.keptSet G) : P.pk G (P.blk t) = P.blk t :=
  pk_of_mem hk (P.blk_pos t)

lemma key_lt_iff {t t' : ℕ} (ht : t < P.m) (ht' : t' < P.m) :
    P.key G t < P.key G t' ↔ P.pk G (P.blk t) < P.pk G (P.blk t') ∨
      (P.pk G (P.blk t) = P.pk G (P.blk t') ∧ P.off G t < P.off G t') :=
  mul_add_lt_iff (h.off_lt ht) (h.off_lt ht')

lemma key_eq_iff {t t' : ℕ} (ht : t < P.m) (ht' : t' < P.m) :
    P.key G t = P.key G t' ↔ P.pk G (P.blk t) = P.pk G (P.blk t') ∧ P.off G t = P.off G t' :=
  mul_add_eq_iff (h.off_lt ht) (h.off_lt ht')

lemma key_of_blk_eq {t t' : ℕ} (hb : P.blk t = P.blk t') : P.key G t = P.key G t' := by
  unfold key off
  rw [hb]

lemma key_le {t : ℕ} (ht : t < P.m) : P.key G t ≤ P.M * P.nbk := by
  unfold key
  have hb := h.blk_le_nbk ht
  by_cases hk : P.blk t ∈ P.keptSet G
  · rw [h.off_zero hk, h.pk_blk_of_kept hk, add_zero]
    exact Nat.mul_le_mul_left _ hb
  · obtain ⟨hp, -, -⟩ := h.interval_of_not_kept (P.blk_pos t) hb hk
    have h1 := h.off_lt ht
    have : P.M * (P.pk G (P.blk t) + 1) ≤ P.M * P.nbk := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega

/-- Two positions in non-kept blocks with the same previous kept block lie in one interval. -/
lemma same_interval {t t' : ℕ} (ht : t < P.m) (ht' : t' < P.m) (hk : P.blk t ∉ P.keptSet G)
    (hk' : P.blk t' ∉ P.keptSet G) (hp : P.pk G (P.blk t) = P.pk G (P.blk t')) :
    P.nk G (P.blk t') = P.nk G (P.blk t) ∧
      t' ∈ Ico (P.t0 G (P.blk t)) (P.t1 G (P.blk t)) ∧
      P.mvB G (P.blk t') = Iv.mvI P.π (P.t0 G (P.blk t)) (P.t1 G (P.blk t)) (P.pk G (P.blk t))
        (P.nI G (P.blk t)) P.X G (P.blk t') := by
  obtain ⟨hp1, hn1, hall⟩ := h.interval_of_not_kept (P.blk_pos t) (h.blk_le_nbk ht) hk
  obtain ⟨hp1', hn1', -⟩ := h.interval_of_not_kept (P.blk_pos t') (h.blk_le_nbk ht') hk'
  have hlt : P.blk t' < P.nk G (P.blk t) := by
    by_contra hge
    push Not at hge
    have hnm := (h.nk_spec (h.blk_le_nbk ht)).1
    have hb1 : 1 ≤ P.nk G (P.blk t) := (h.kept_bounds hnm).1
    have := (pk_spec (P := P) (G := G) (P.blk_pos t')).2.2 _ hnm hge
    omega
  obtain ⟨-, hpe, hne⟩ := hall (P.blk t') (by omega) hlt
  refine ⟨hne, mem_Ico.2 ((h.mem_interval_iff ht').2 ⟨by omega, hlt⟩), ?_⟩
  unfold mvB t0 t1 nI
  rw [hpe, hne]

lemma key_mono {t t' : ℕ} (ht' : t' < P.m) (htt' : t ≤ t') (hs : P.sd t = P.sd t') :
    P.key G t ≤ P.key G t' := by
  have ht : t < P.m := by omega
  have hbb := P.blk_mono htt'
  have hpp := pk_mono (P := P) (G := G) (P.blk_pos t) hbb
  rcases Nat.lt_or_eq_of_le hpp with hlt | heq
  · exact ((h.key_lt_iff ht ht').2 (Or.inl hlt)).le
  · unfold key
    rw [heq]
    apply Nat.add_le_add_left
    by_cases hk : P.blk t ∈ P.keptSet G
    · rw [h.off_zero hk]; exact Nat.zero_le _
    · have hk' : P.blk t' ∉ P.keptSet G := by
        intro hk'
        obtain ⟨hp, -, -⟩ := h.interval_of_not_kept (P.blk_pos t) (h.blk_le_nbk ht) hk
        rw [h.pk_blk_of_kept hk'] at heq
        omega
      obtain ⟨-, hI', hmv⟩ := h.same_interval ht ht' hk hk' heq
      obtain ⟨hI, hH⟩ := h.pos_interval ht hk
      unfold off
      rw [ite_eq_right hk, ite_eq_right hk', hmv]
      exact hH.mvI_mono hI hI' htt' hs

lemma key_side {t t' : ℕ} (ht : t < P.m) (ht' : t' < P.m) (he : P.key G t = P.key G t') :
    P.sd t = P.sd t' := by
  obtain ⟨hp, ho⟩ := (h.key_eq_iff ht ht').1 he
  by_cases hk : P.blk t ∈ P.keptSet G
  · have hk' : P.blk t' ∈ P.keptSet G := by
      by_contra hk'
      have := h.off_pos ht' hk'
      rw [h.off_zero hk] at ho
      omega
    rw [h.pk_blk_of_kept hk, h.pk_blk_of_kept hk'] at hp
    exact P.blk_same hp
  · have hk' : P.blk t' ∉ P.keptSet G := by
      intro hk'
      have := h.off_pos ht hk
      rw [h.off_zero hk'] at ho
      omega
    obtain ⟨-, hI', hmv⟩ := h.same_interval ht ht' hk hk' hp
    obtain ⟨hI, hH⟩ := h.pos_interval ht hk
    unfold off at ho
    rw [ite_eq_right hk, ite_eq_right hk', hmv] at ho
    exact hH.mvI_single hI hI' ho

lemma key_first {t : ℕ} (hb : P.blk t = 1) : P.key G t = P.M := by
  have hk : P.blk t ∈ P.keptSet G := hb ▸ one_mem_kept
  unfold key
  rw [h.off_zero hk, h.pk_blk_of_kept hk, hb]
  ring

lemma key_gt_first {t : ℕ} (ht : t < P.m) (hb : P.blk t ≠ 1) : P.M < P.key G t := by
  have hb1 := P.blk_pos t
  have hM : 4 ≤ P.M := by unfold M; omega
  unfold key
  by_cases hk : P.blk t ∈ P.keptSet G
  · rw [h.off_zero hk, h.pk_blk_of_kept hk, add_zero]
    have : P.M * 2 ≤ P.M * P.blk t := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 := h.off_pos ht hk
    have hpk := (h.kept_bounds (pk_spec (P := P) (G := G) hb1).1).1
    have : P.M * 1 ≤ P.M * P.pk G (P.blk t) := Nat.mul_le_mul_left _ hpk
    omega

lemma key_last {t : ℕ} (hb : P.blk t = P.nbk) : P.key G t = P.M * P.nbk := by
  have hk : P.blk t ∈ P.keptSet G := hb ▸ nbk_mem_kept
  unfold key
  rw [h.off_zero hk, h.pk_blk_of_kept hk, hb, add_zero]

lemma key_lt_last {t : ℕ} (ht : t < P.m) (hb : P.blk t < P.nbk) : P.key G t < P.M * P.nbk := by
  have hb1 := P.blk_pos t
  unfold key
  by_cases hk : P.blk t ∈ P.keptSet G
  · rw [h.off_zero hk, h.pk_blk_of_kept hk, add_zero]
    have hM : 4 ≤ P.M := by unfold M; omega
    exact Nat.mul_lt_mul_of_pos_left hb (by omega)
  · obtain ⟨hp, -, -⟩ := h.interval_of_not_kept hb1 (h.blk_le_nbk ht) hk
    have h1 := h.off_lt ht
    have : P.M * (P.pk G (P.blk t) + 1) ≤ P.M * P.nbk := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega

/-! #### The new order -/

lemma ord_perm : (P.ord G).Perm (List.range P.m) :=
  sortK_perm fun _x hx => h.key_le (List.mem_range.1 hx)

lemma mem_ord {x : ℕ} : x ∈ P.ord G ↔ x < P.m := by
  rw [h.ord_perm.mem_iff, List.mem_range]

lemma ord_nodup : (P.ord G).Nodup := h.ord_perm.nodup_iff.2 List.nodup_range

lemma ord_length : (P.ord G).length = P.m := by
  rw [h.ord_perm.length_eq, List.length_range]

lemma ord_pairwise : (P.ord G).Pairwise (lexR (P.key G)) :=
  sortK_pairwise_lex List.pairwise_lt_range

lemma ord_filter (b : Bool) :
    (P.ord G).filter (fun t => P.sd t = b) = (List.range P.m).filter (fun t => P.sd t = b) := by
  unfold ord
  rw [sortK_filter]
  apply sortK_eq_self
  · refine (List.pairwise_lt_range.sublist List.filter_sublist).imp_of_mem ?_
    intro a c ha hc hac
    rw [List.mem_filter, List.mem_range] at ha hc
    simp only [decide_eq_true_eq] at ha hc
    exact h.key_mono hc.1 hac.le (by rw [ha.2, hc.2])
  · intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    exact h.key_le hx.1

lemma ord_prefix {i : ℕ} (hi : i ≤ P.m) (hs : ∀ t < i, P.sd t = P.sd 0) :
    (P.ord G).take i = List.range i := by
  have hs1m : P.st 2 ≤ P.m := P.st_le 2
  have hmem : ∀ t < P.m, (t < P.st 2 ↔ P.blk t = 1) := fun t ht => by
    rw [lt_st_iff ht]; have := P.blk_pos t; omega
  have his1 : i ≤ P.st 2 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Nat.zero_le _
    · have hb : P.blk (i - 1) = 1 := by
        have := blkF_const (sd := P.sd) (x := 0) (y := i - 1) (Nat.zero_le _)
          (fun z _ hz => hs z (by omega))
        unfold blk
        rw [← this]
        rfl
      have := (hmem (i - 1) (by omega)).2 hb
      omega
  have hord : P.ord G = List.range (P.st 2) ++
      sortK (P.key G) (P.M * P.nbk) (List.range' (P.st 2) (P.m - P.st 2)) := by
    unfold ord
    rw [range_split2 hs1m, sortK_append_of_lt]
    · congr 1
      apply sortK_eq_self
      · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := P.st 2))
        intro a c ha hc _
        rw [List.mem_range] at ha hc
        rw [h.key_first ((hmem a (by omega)).1 ha), h.key_first ((hmem c (by omega)).1 hc)]
      · intro x hx
        rw [List.mem_range] at hx
        exact h.key_le (by omega)
    · intro x hx y hy
      rw [List.mem_range] at hx
      rw [List.mem_range'_1] at hy
      rw [h.key_first ((hmem x (by omega)).1 hx)]
      exact h.key_gt_first (by omega) (fun hb => by have := (hmem y (by omega)).2 hb; omega)
  rw [hord, List.take_append_of_le_length (by simp; omega), List.take_range, min_eq_left his1]

lemma ord_suffix {j : ℕ} (hj : j ≤ P.m) (hs : ∀ t, j ≤ t → t < P.m → P.sd t = P.sd j) :
    (P.ord G).drop j = List.range' j (P.m - j) := by
  rcases Nat.lt_or_eq_of_le hj with hjm | rfl
  · have hmem : ∀ t < P.m, (t < P.st P.nbk ↔ P.blk t < P.nbk) := fun t ht => lt_st_iff ht
    have hjb : P.blk j = P.nbk := by
      unfold nbk blk
      exact blkF_const (by omega) (fun z hz1 hz2 => hs z hz1 (by omega))
    have hjs : P.st P.nbk ≤ j := by
      by_contra hlt
      push Not at hlt
      have := (hmem j hjm).1 hlt
      omega
    have hsLm : P.st P.nbk ≤ P.m := P.st_le _
    have hlast : ∀ y, P.st P.nbk ≤ y → y < P.m → P.blk y = P.nbk := by
      intro y hy1 hy2
      have h1 : ¬ P.blk y < P.nbk := fun hlt => by have := (hmem y hy2).2 hlt; omega
      have h2 := h.blk_le_nbk hy2
      omega
    have hperm : (sortK (P.key G) (P.M * P.nbk) (List.range (P.st P.nbk))).Perm
        (List.range (P.st P.nbk)) :=
      sortK_perm fun x hx => h.key_le (by rw [List.mem_range] at hx; omega)
    have hord : P.ord G = sortK (P.key G) (P.M * P.nbk) (List.range (P.st P.nbk)) ++
        List.range' (P.st P.nbk) (P.m - P.st P.nbk) := by
      unfold ord
      rw [range_split2 hsLm, sortK_append_of_lt]
      · congr 1
        apply sortK_eq_self
        · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range'
          intro a c ha hc _
          rw [List.mem_range'_1] at ha hc
          rw [h.key_last (hlast a (by omega) (by omega)), h.key_last (hlast c (by omega) (by omega))]
        · intro x hx
          rw [List.mem_range'_1] at hx
          exact h.key_le (by omega)
      · intro x hx y hy
        rw [List.mem_range] at hx
        rw [List.mem_range'_1] at hy
        rw [h.key_last (hlast y (by omega) (by omega))]
        exact h.key_lt_last (by omega) ((hmem x (by omega)).1 hx)
    rw [hord, List.drop_append, List.drop_eq_nil_of_le (by rw [hperm.length_eq]; simp; omega),
      List.nil_append, List.drop_range', hperm.length_eq, List.length_range]
    congr 1 <;> omega
  · rw [List.drop_eq_nil_of_le (by rw [h.ord_length])]
    simp

lemma ord_segment {j i : ℕ} (hji : j + i ≤ P.m) (hs : ∀ t, j ≤ t → t < j + i → P.sd t = P.sd j) :
    ∃ q, q + i ≤ P.m ∧ ((P.ord G).drop q).take i = List.range' j i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨0, by omega, by simp⟩
  · have hc : ∀ x ∈ List.range' j i, P.key G x = P.key G j := by
      intro x hx
      rw [List.mem_range'_1] at hx
      apply h.key_of_blk_eq
      unfold blk
      exact (blkF_const (by omega : j ≤ x) (fun z hz1 hz2 => hs z hz1 (by omega))).symm
    have hinf := sortK_infix (key := P.key G) (K := P.M * P.nbk) (l₁ := List.range j)
      (l₂ := List.range' (j + i) (P.m - j - i)) (h.key_le (by omega)) hc
    rw [← range_split3 hji] at hinf
    obtain ⟨s, u, hsu⟩ := hinf
    have hlen := congrArg List.length hsu
    rw [← ord] at hsu hlen
    simp only [List.length_append, List.length_range'] at hlen
    rw [h.ord_length] at hlen
    refine ⟨s.length, by omega, ?_⟩
    rw [← hsu, List.append_assoc, List.drop_left, List.take_left' (by simp)]

lemma mem_ord_take {p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ P.m) {x : ℕ} :
    x ∈ (P.ord G).take p ↔ x < P.m ∧
      (x = (P.ord G)[p - 1]'(by rw [h.ord_length]; omega) ∨
        lexR (P.key G) x ((P.ord G)[p - 1]'(by rw [h.ord_length]; omega))) := by
  have hlt : p - 1 < (P.ord G).length := by rw [h.ord_length]; omega
  have e1 : (P.ord G).take p = (P.ord G).take (p - 1) ++ [(P.ord G)[p - 1]] := by
    have := List.take_append_getElem hlt
    rw [show p - 1 + 1 = p by omega] at this
    exact this.symm
  have e2 : P.ord G = (P.ord G).take (p - 1) ++ (P.ord G)[p - 1] :: (P.ord G).drop p := by
    have := List.drop_eq_getElem_cons hlt
    rw [show p - 1 + 1 = p by omega] at this
    rw [← this, List.take_append_drop]
  have hpw := h.ord_pairwise
  have hnd := h.ord_nodup
  rw [e2] at hpw hnd
  rw [e1, mem_prefix_of_pairwise (fun _ _ => lexR_asymm) hpw hnd, ← e2, h.mem_ord]

lemma ord_width {p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ P.m) :
    outCompl G (P.D ∪ P.π.un ((P.ord G).take p).toFinset) ≤ k := by
  have hlt : p - 1 < (P.ord G).length := by rw [h.ord_length]; omega
  have hem : (P.ord G)[p - 1] < P.m := h.mem_ord.1 (List.getElem_mem hlt)
  have hP : ((P.ord G).take p).toFinset = (range P.m).filter
      (fun x => x = (P.ord G)[p - 1] ∨ lexR (P.key G) x (P.ord G)[p - 1]) := by
    ext x
    rw [List.mem_toFinset, h.mem_ord_take hp1 hpm, mem_filter, mem_range]
  rw [hP]
  generalize (P.ord G)[p - 1] = e at hem ⊢
  by_cases hk : P.blk e ∈ P.keptSet G
  · have hset : (range P.m).filter (fun x => x = e ∨ lexR (P.key G) x e) = range (e + 1) := by
      ext x
      rw [mem_filter, mem_range, mem_range]
      constructor
      · rintro ⟨hx, hxe | hl⟩
        · omega
        · unfold lexR at hl
          rcases hl with hl | ⟨-, hxe⟩
          · rw [h.key_lt_iff hx hem, h.pk_blk_of_kept hk, h.off_zero hk] at hl
            rcases hl with hl | ⟨-, hl⟩
            · have hb : P.blk x < P.blk e := by
                by_contra hge
                push Not at hge
                have := (pk_spec (P := P) (G := G) (P.blk_pos x)).2.2 _ hk hge
                omega
              by_contra hxe
              push Not at hxe
              have := P.blk_mono (show e ≤ x by omega)
              omega
            · omega
          · omega
      · intro hxe
        refine ⟨by omega, ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hxe) with hlt' | rfl
        · right
          have hbx := P.blk_mono hlt'.le
          rcases Nat.lt_or_eq_of_le hbx with hb | hb
          · left
            rw [h.key_lt_iff (by omega) hem, h.pk_blk_of_kept hk]
            left
            exact lt_of_le_of_lt (pk_spec (P := P) (G := G) (P.blk_pos x)).2.1 hb
          · right
            exact ⟨h.key_of_blk_eq hb, hlt'⟩
        · left; rfl
    rw [hset]
    exact h.width (e + 1) (by omega)
  · obtain ⟨hI, hH⟩ := h.pos_interval hem hk
    obtain ⟨hp, hn, hall⟩ := h.interval_of_not_kept (P.blk_pos e) (h.blk_le_nbk hem) hk
    have ht1 : P.t1 G (P.blk e) ≤ P.m := P.st_le _
    have ht0 : P.t0 G (P.blk e) ≤ P.m := P.st_le _
    have hoffe : P.off G e = Iv.mvI P.π (P.t0 G (P.blk e)) (P.t1 G (P.blk e))
        (P.pk G (P.blk e)) (P.nI G (P.blk e)) P.X G (P.blk e) := by
      unfold off mvB; rw [ite_eq_right hk]
    have hset : (range P.m).filter (fun x => x = e ∨ lexR (P.key G) x e) =
        range (P.t0 G (P.blk e)) ∪ (Ico (P.t0 G (P.blk e)) (P.t1 G (P.blk e))).filter
          (fun x => lexR (fun y => Iv.mvI P.π (P.t0 G (P.blk e)) (P.t1 G (P.blk e))
            (P.pk G (P.blk e)) (P.nI G (P.blk e)) P.X G (P.π.blk y)) x e ∨ x = e) := by
      ext x
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      constructor
      · rintro ⟨hx, hxe⟩
        by_cases hx0 : x < P.t0 G (P.blk e)
        · exact Or.inl hx0
        · by_cases hx1 : x < P.t1 G (P.blk e)
          · right
            refine ⟨⟨by omega, hx1⟩, ?_⟩
            have hxI := (h.mem_interval_iff (β := P.blk e) hx).1 ⟨by omega, hx1⟩
            obtain ⟨hxk, hxp, -⟩ := hall (P.blk x) hxI.1 hxI.2
            obtain ⟨-, -, hmv⟩ := h.same_interval hem hx hk hxk hxp.symm
            have hoffx : P.off G x = Iv.mvI P.π (P.t0 G (P.blk e)) (P.t1 G (P.blk e))
                (P.pk G (P.blk e)) (P.nI G (P.blk e)) P.X G (P.blk x) := by
              unfold off; rw [ite_eq_right hxk, hmv]
            rcases hxe with rfl | hl
            · exact Or.inr rfl
            · left
              unfold lexR at hl ⊢
              rw [h.key_lt_iff hx hem, h.key_eq_iff hx hem, hxp, hoffx, hoffe] at hl
              show _ < _ ∨ _ = _ ∧ _
              rcases hl with (hl | ⟨-, hl⟩) | ⟨⟨-, hl⟩, hl'⟩
              · omega
              · exact Or.inl hl
              · exact Or.inr ⟨hl, hl'⟩
          · exfalso
            have hge : P.nk G (P.blk e) ≤ P.blk x := by
              have := (h.mem_interval_iff (β := P.blk e) hx)
              unfold t1 at hx1
              rw [lt_st_iff hx] at hx1
              omega
            have hnm := (h.nk_spec (h.blk_le_nbk hem)).1
            have hpx := (pk_spec (P := P) (G := G) (P.blk_pos x)).2.2 _ hnm hge
            have hxe1 : x ≠ e := by rintro rfl; omega
            rcases hxe with hxe | hl
            · exact hxe1 hxe
            · unfold lexR at hl
              rw [h.key_lt_iff hx hem, h.key_eq_iff hx hem] at hl
              omega
      · rintro (hx0 | ⟨⟨hx0, hx1⟩, hxe⟩)
        · have hxm : x < P.m := by omega
          refine ⟨hxm, Or.inr (Or.inl ?_)⟩
          have hbx : P.blk x ≤ P.pk G (P.blk e) := by
            unfold t0 at hx0
            rw [lt_st_iff hxm] at hx0
            omega
          have hpx := pk_mono (P := P) (G := G) (P.blk_pos x) (show P.blk x ≤ P.blk e by omega)
          rw [h.key_lt_iff (by omega) hem]
          rcases Nat.lt_or_eq_of_le hpx with hlt' | heq
          · exact Or.inl hlt'
          · right
            refine ⟨heq, ?_⟩
            have hpl := (pk_spec (P := P) (G := G) (P.blk_pos x)).2.1
            have hbk : P.blk x ∈ P.keptSet G := by
              have : P.blk x = P.pk G (P.blk x) := by omega
              rw [this]
              exact (pk_spec (P := P) (G := G) (P.blk_pos x)).1
            rw [h.off_zero hbk]
            exact h.off_pos hem hk
        · have hx : x < P.m := by omega
          refine ⟨hx, ?_⟩
          have hxI := (h.mem_interval_iff (β := P.blk e) hx).1 ⟨hx0, hx1⟩
          obtain ⟨hxk, hxp, -⟩ := hall (P.blk x) hxI.1 hxI.2
          obtain ⟨-, -, hmv⟩ := h.same_interval hem hx hk hxk hxp.symm
          have hoffx : P.off G x = Iv.mvI P.π (P.t0 G (P.blk e)) (P.t1 G (P.blk e))
              (P.pk G (P.blk e)) (P.nI G (P.blk e)) P.X G (P.blk x) := by
            unfold off; rw [ite_eq_right hxk, hmv]
          rcases hxe with hl | rfl
          · right
            unfold lexR at hl ⊢
            rw [h.key_lt_iff hx hem, h.key_eq_iff hx hem, hxp, hoffx, hoffe]
            change _ < _ ∨ _ = _ ∧ _ at hl
            rcases hl with hl | ⟨hl, hl'⟩
            · exact Or.inl (Or.inr ⟨rfl, hl⟩)
            · exact Or.inr ⟨⟨rfl, hl⟩, hl'⟩
          · exact Or.inl rfl
    rw [hset, PathFn.un_union, ← union_assoc]
    exact hH.new_width hI

lemma ord_groups : ∃ gs : List (List ℕ), P.ord G = gs.flatten ∧
    gs.length ≤ (4 * k + 3) * (P.RC G + 2) ∧ ∀ g ∈ gs, ∀ x ∈ g, ∀ y ∈ g, P.sd x = P.sd y := by
  obtain ⟨gs, hgs, hlen, hc⟩ := sortK_groups (key := P.key G) (P.M * P.nbk) (List.range P.m)
  refine ⟨gs, hgs, ?_, ?_⟩
  · refine hlen.trans ?_
    set T : ℕ → Finset ℕ := fun b => insert (P.M * b)
      ((Ico (P.st (b + 1)) (P.st (P.nk G (b + 1)))).image (P.key G)) with hT
    have himg : ((List.range P.m).map (P.key G)).toFinset ⊆ (P.keptSet G).biUnion T := by
      intro v hv
      rw [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      rw [List.mem_range] at ht
      obtain ⟨hbm, hbl, -⟩ := pk_spec (P := P) (G := G) (P.blk_pos t)
      rw [mem_biUnion]
      refine ⟨P.pk G (P.blk t), hbm, ?_⟩
      rw [hT, mem_insert, mem_image]
      by_cases hk : P.blk t ∈ P.keptSet G
      · left
        unfold key
        rw [h.off_zero hk, add_zero]
      · right
        obtain ⟨hp, hn, hall⟩ := h.interval_of_not_kept (P.blk_pos t) (h.blk_le_nbk ht) hk
        have hne := (hall (P.pk G (P.blk t) + 1) (by omega) (by omega)).2.2
        refine ⟨t, ?_, rfl⟩
        rw [mem_Ico, hne, ← not_lt, lt_st_iff ht, lt_st_iff ht]
        omega
    have hcard : ∀ b ∈ P.keptSet G, (T b).card ≤ 4 * k + 3 := by
      intro b hb
      have hb1 := (h.kept_bounds hb).1
      rw [hT]
      refine (card_insert_le _ _).trans ?_
      suffices ((Ico (P.st (b + 1)) (P.st (P.nk G (b + 1)))).image (P.key G)).card ≤ 4 * k + 2
        by omega
      by_cases hc1 : b + 1 ≤ P.nbk ∧ b + 1 ∉ P.keptSet G
      · obtain ⟨hc1, hc2⟩ := hc1
        have hH := h.iv_hyp (by omega) hc1 hc2
        obtain ⟨hpkm, hpkl, hpkmax⟩ := pk_spec (P := P) (G := G) (show 1 ≤ b + 1 by omega)
        have hpk : P.pk G (b + 1) = b := by
          have := hpkmax b hb (by omega)
          have hne : P.pk G (b + 1) ≠ b + 1 := fun e => hc2 (e ▸ hpkm)
          omega
        have ht0 : P.t0 G (b + 1) = P.st (b + 1) := by unfold t0; rw [hpk]
        have ht1 : P.t1 G (b + 1) = P.st (P.nk G (b + 1)) := rfl
        obtain ⟨-, -, hall⟩ := h.interval_of_not_kept (show 1 ≤ b + 1 by omega) hc1 hc2
        have hsub : (Ico (P.st (b + 1)) (P.st (P.nk G (b + 1)))).image (P.key G) ⊆
            ((Ico (P.t0 G (b + 1)) (P.t1 G (b + 1))).image fun t =>
              Iv.mvI P.π (P.t0 G (b + 1)) (P.t1 G (b + 1)) (P.pk G (b + 1)) (P.nI G (b + 1))
                P.X G (P.π.blk t)).image (P.M * b + ·) := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
          rw [← ht0, ← ht1] at hx
          have hxm : x < P.m := lt_of_lt_of_le (mem_Ico.1 hx).2 (P.st_le _)
          have hxI := (h.mem_interval_iff (β := b + 1) hxm).1 (mem_Ico.1 hx)
          obtain ⟨hxk, hxp, hxn⟩ := hall (P.blk x) hxI.1 hxI.2
          refine mem_image.2 ⟨_, mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
          unfold key off mvB t0 t1 nI
          rw [ite_eq_right hxk, hxp, hxn, hpk]
          rfl
        refine (card_le_card hsub).trans (card_image_le.trans ?_)
        exact hH.card_mv_le
      · have hnk : P.nk G (b + 1) = b + 1 := by
          by_cases hc3 : b + 1 ≤ P.nbk
          · have : b + 1 ∈ P.keptSet G := by
              by_contra hc4; exact hc1 ⟨hc3, hc4⟩
            exact h.nk_of_mem this
          · exact h.nk_of_gt (by omega)
        rw [hnk, Ico_self, image_empty, card_empty]
        exact Nat.zero_le _
    calc (((List.range P.m).map (P.key G)).toFinset).card
        ≤ ((P.keptSet G).biUnion T).card := card_le_card himg
      _ ≤ ∑ b ∈ P.keptSet G, (T b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ P.keptSet G, (4 * k + 3) := sum_le_sum hcard
      _ = (4 * k + 3) * (P.keptSet G).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ (4 * k + 3) * (P.RC G + 2) := Nat.mul_le_mul_left _ card_kept_le
  · intro g hg x hx y hy
    obtain ⟨c, hcg⟩ := hc g hg
    have hmem : ∀ z ∈ g, z ∈ P.ord G := fun z hz => by
      unfold ord; rw [hgs]; exact List.mem_flatten.2 ⟨g, hg, hz⟩
    exact h.key_side (h.mem_ord.1 (hmem x hx)) (h.mem_ord.1 (hmem y hy))
      ((hcg x hx).trans (hcg y hy).symm)

end Hyp

end PR

/-! ### The path lemma in terms of lists -/

/-- All members of a list lie on one side of the cut. -/
def OneSide (X : Finset V) (l : List (Finset V)) : Prop :=
  (∀ F ∈ l, F ⊆ X) ∨ (∀ F ∈ l, F ⊆ Xᶜ)

omit [Fintype V] in
lemma lunion_map (l : List ℕ) (F : ℕ → Finset V) : lunion (l.map F) = l.toFinset.biUnion F := by
  ext v
  rw [mem_lunion, mem_biUnion]
  constructor
  · rintro ⟨S, hS, hv⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hS
    exact ⟨t, List.mem_toFinset.2 ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨F t, List.mem_map.2 ⟨t, List.mem_toFinset.1 ht, rfl⟩, hv⟩

lemma map_range'_getD {α : Type*} (Fs : List α) (d : α) {j n : ℕ} (h : j + n ≤ Fs.length) :
    (List.range' j n).map (fun t => Fs.getD t d) = (Fs.drop j).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1 h2 ⊢
    rw [List.getElem?_eq_getElem (by omega)]
    simp

namespace PR

variable {P : PR V} {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
lemma pc_eq_lunion {T : ℕ} (hT : T ≤ P.m) : P.π.pc T = P.D ∪ lunion (P.Fs.take T) := by
  unfold PathFn.pc PathFn.un
  rw [← map_range_getD P.Fs ∅ hT, lunion_map]
  congr 1
  congr 1
  ext t
  simp

lemma Hyp.sd_eq_of_oneSide {k : ℕ} (h : P.Hyp G k) {l : List (Finset V)} (hl : OneSide P.X l)
    {t t' : ℕ} (ht : t < P.m) (ht' : t' < P.m) (hF : P.F t ∈ l) (hF' : P.F t' ∈ l) :
    P.sd t = P.sd t' := by
  rcases hl with hl | hl
  · rw [sd_true_iff.2 (hl _ hF), sd_true_iff.2 (hl _ hF')]
  · have h1 : ∀ s, s < P.m → P.F s ∈ l → P.sd s = false := by
      intro s hs hFs
      by_contra hne
      have hsub := sd_true_iff.1 (Bool.eq_true_of_not_eq_false hne)
      obtain ⟨v, hv⟩ := h.nonempty _ (F_mem hs)
      exact (mem_compl.1 (hl _ hFs hv)) (hsub hv)
    rw [h1 t ht hF, h1 t' ht' hF']

omit [Fintype V] [DecidableEq V] in
lemma F_mem_take {t i : ℕ} (hti : t < i) (hi : i ≤ P.m) : P.F t ∈ P.Fs.take i := by
  rw [← map_range_getD P.Fs ∅ hi]
  exact List.mem_map.2 ⟨t, List.mem_range.2 hti, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma F_mem_drop_take {t j i : ℕ} (h1 : j ≤ t) (h2 : t < j + i) (hji : j + i ≤ P.m) :
    P.F t ∈ (P.Fs.drop j).take i := by
  rw [← map_range'_getD P.Fs ∅ hji]
  exact List.mem_map.2 ⟨t, List.mem_range'_1.2 ⟨h1, h2⟩, rfl⟩

/-- **Lemma 5.1 on one path.** -/
theorem path_reorder {k : ℕ} (h : P.Hyp G k) :
    ∃ Fs' : List (Finset V), Fs'.Perm P.Fs ∧
      (∀ p, 1 ≤ p → p ≤ P.Fs.length → outCompl G (P.D ∪ lunion (Fs'.take p)) ≤ k) ∧
      (∀ b : Bool, Fs'.filter (fun F => decide (F ⊆ P.X) = b) =
        P.Fs.filter (fun F => decide (F ⊆ P.X) = b)) ∧
      (∀ i ≤ P.Fs.length, OneSide P.X (P.Fs.take i) → Fs'.take i = P.Fs.take i) ∧
      (∀ j ≤ P.Fs.length, OneSide P.X (P.Fs.drop j) → Fs'.drop j = P.Fs.drop j) ∧
      (∀ j i, j + i ≤ P.Fs.length → OneSide P.X ((P.Fs.drop j).take i) →
        ∃ q, q + i ≤ P.Fs.length ∧ (Fs'.drop q).take i = (P.Fs.drop j).take i) ∧
      (∃ gs : List (List (Finset V)), Fs' = gs.flatten ∧
        gs.length ≤ (4 * k + 3) * (P.RC G + 2) ∧ ∀ g ∈ gs, OneSide P.X g) := by
  have hmF : (List.range P.m).map P.F = P.Fs := map_range_getD_length P.Fs ∅
  have hmdef : P.m = P.Fs.length := rfl
  refine ⟨(P.ord G).map P.F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmF]
    exact h.ord_perm.map _
  · intro p hp1 hpm
    rw [← List.map_take, lunion_map]
    exact h.ord_width hp1 hpm
  · intro b
    rw [List.filter_map]
    conv_rhs => rw [← hmF, List.filter_map]
    congr 1
    have e : ((fun F => decide (decide (F ⊆ P.X) = b)) ∘ P.F) = fun t => decide (P.sd t = b) := by
      funext t; rfl
    rw [e]
    exact h.ord_filter b
  · intro i hi hs
    have hc : ∀ t < i, P.sd t = P.sd 0 := by
      intro t ht
      exact h.sd_eq_of_oneSide hs (by omega) (by have := h.m_pos; omega)
        (F_mem_take ht hi) (F_mem_take (by omega) hi)
    rw [← List.map_take, h.ord_prefix hi hc]
    exact map_range_getD P.Fs ∅ hi
  · intro j hj hs
    rcases Nat.lt_or_eq_of_le hj with hjm | hjm
    · have hdt : (P.Fs.drop j).take (P.m - j) = P.Fs.drop j :=
        List.take_of_length_le (by simp; omega)
      have hc : ∀ t, j ≤ t → t < P.m → P.sd t = P.sd j := by
        intro t hjt htm
        have hs' : OneSide P.X ((P.Fs.drop j).take (P.m - j)) := by rw [hdt]; exact hs
        exact h.sd_eq_of_oneSide hs' htm (by omega)
          (F_mem_drop_take hjt (by omega) (by omega))
          (F_mem_drop_take le_rfl (by omega) (by omega))
      rw [← List.map_drop, h.ord_suffix hj hc, ← hdt]
      exact map_range'_getD P.Fs ∅ (by omega)
    · rw [List.drop_eq_nil_of_le (by simp [h.ord_length]; omega),
        List.drop_eq_nil_of_le (by omega)]
  · intro j i hji hs
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨0, by omega, by simp⟩
    obtain ⟨q, hq, hqe⟩ := h.ord_segment hji (fun t h1 h2 =>
      h.sd_eq_of_oneSide hs (by omega) (by omega)
        (F_mem_drop_take h1 h2 hji) (F_mem_drop_take le_rfl (by omega) hji))
    refine ⟨q, hq, ?_⟩
    rw [← List.map_drop, ← List.map_take, hqe]
    exact map_range'_getD P.Fs ∅ hji
  · obtain ⟨gs, hgs, hlen, hside⟩ := h.ord_groups
    refine ⟨gs.map (List.map P.F), ?_, by simpa using hlen, ?_⟩
    · rw [hgs, List.map_flatten]
    · intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      have hmem : ∀ z ∈ g0, z < P.m := fun z hz => h.mem_ord.1 (by
        unfold ord at *; rw [hgs]; exact List.mem_flatten.2 ⟨g0, hg0, hz⟩)
      by_cases hall : ∀ z ∈ g0, P.sd z = true
      · left
        intro F hF
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hF
        exact sd_true_iff.1 (hall z hz)
      · right
        push Not at hall
        obtain ⟨z0, hz0, hz0s⟩ := hall
        intro F hF
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hF
        have : P.sd z = false := by
          rw [hside g0 hg0 z hz z0 hz0]; simpa using hz0s
        exact h.sd_false_sub (hmem z hz) this

end PR

end CwApprox
