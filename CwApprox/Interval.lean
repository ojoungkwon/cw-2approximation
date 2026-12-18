import CwApprox.Records
import CwApprox.Claim52
import CwApprox.SortK

/-!
# Reordering one interval of blocks on a path

The side subtrees of a path are indexed by their positions `t = 0, 1, …` from the bottom.
An *interval* is a range `[t0, t1)` of positions forming the blocks `p + 1, …, p + n` of the
path, along which the record of the path clusters does not change.  We apply Claim 5.2 to the
interval (with the rectangle of Lemma 3.1) and obtain move numbers `mvI β` for its blocks.
The interval is then reordered by sorting its positions lexicographically by
`(mvI (blk t), t)`, and every cluster along the new order has out complexity at most `k`.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The data of a path: the lower cluster `D`, the side subtrees `F t`, their sides (`true` for
the side `X`) and their block numbers. -/
structure PathFn (V : Type*) where
  D : Finset V
  F : ℕ → Finset V
  sd : ℕ → Bool
  blk : ℕ → ℕ

namespace PathFn

variable (π : PathFn V)

/-- The union of the side subtrees at a set of positions. -/
def un (P : Finset ℕ) : Finset V := P.biUnion π.F

/-- The cluster after the first `T` side subtrees. -/
def pc (T : ℕ) : Finset V := π.D ∪ π.un (range T)

omit [Fintype V] in
lemma un_union (P Q : Finset ℕ) : π.un (P ∪ Q) = π.un P ∪ π.un Q := union_biUnion

omit [Fintype V] in
lemma un_mono {P Q : Finset ℕ} (h : P ⊆ Q) : π.un P ⊆ π.un Q :=
  biUnion_subset_biUnion_of_subset_left _ h

omit [Fintype V] in
lemma mem_un {P : Finset ℕ} {v : V} : v ∈ π.un P ↔ ∃ t ∈ P, v ∈ π.F t := mem_biUnion

omit [Fintype V] in
lemma un_empty : π.un ∅ = ∅ := by simp [un]

omit [Fintype V] in
lemma pc_eq {t0 T : ℕ} (h : t0 ≤ T) : π.pc T = π.pc t0 ∪ π.un (Ico t0 T) := by
  unfold pc
  rw [union_assoc, ← un_union, range_eq_Ico, range_eq_Ico,
    Ico_union_Ico_eq_Ico (Nat.zero_le _) h]

end PathFn

namespace Iv

variable (π : PathFn V) (t0 t1 p n : ℕ)

/-- The number of positions in `[t0, t)` on side `σ`. -/
def rk (σ : Bool) (t : ℕ) : ℕ := ((Ico t0 t).filter fun x => π.sd x = σ).card

/-- The number of positions on side `σ` in the first `c` blocks of the interval. -/
def Jc (σ : Bool) (c : ℕ) : ℕ :=
  ((Ico t0 t1).filter fun x => π.sd x = σ ∧ π.blk x ≤ p + c).card

/-- The side of the `s`-th block of the interval. -/
def side (s : ℕ) : Bool := decide (∃ t ∈ Ico t0 t1, π.blk t = p + s ∧ π.sd t = true)

variable (X : Finset V)

/-- The sets `A_i` of Lemma 3.1 for the interval. -/
def As (i : ℕ) : Finset V :=
  (π.pc t0 ∩ X) ∪ π.un ((Ico t0 t1).filter fun x => π.sd x = true ∧ rk π t0 true x < i)

/-- The sets `B_j` of Lemma 3.1 for the interval. -/
def Bs (j : ℕ) : Finset V :=
  (π.pc t0 ∩ Xᶜ) ∪ π.un ((Ico t0 t1).filter fun x => π.sd x = false ∧ rk π t0 false x < j)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The move number of the `s`-th block of the interval. -/
def mvL (s : ℕ) : ℕ :=
  Claim52.mv n (side π t0 t1 p) (Jc π t0 t1 p true) (Jc π t0 t1 p false)
    (rA G (As π t0 t1 X) (Bs π t0 t1 X)) (rB G (As π t0 t1 X) (Bs π t0 t1 X)) s

/-- The move number of block `β`. -/
def mvI (β : ℕ) : ℕ := mvL π t0 t1 p n X G (β - p)

/-- The hypotheses on an interval. -/
structure Hyp (k : ℕ) : Prop where
  lt : t0 < t1
  blk_gt : ∀ t ∈ Ico t0 t1, p < π.blk t
  blk_le : ∀ t ∈ Ico t0 t1, π.blk t ≤ p + n
  mono : ∀ t ∈ Ico t0 t1, ∀ t' ∈ Ico t0 t1, t ≤ t' → π.blk t ≤ π.blk t'
  surj : ∀ s, 1 ≤ s → s ≤ n → ∃ t ∈ Ico t0 t1, π.blk t = p + s
  same : ∀ t ∈ Ico t0 t1, ∀ t' ∈ Ico t0 t1, π.blk t = π.blk t' → π.sd t = π.sd t'
  sideA : ∀ t ∈ Ico t0 t1, π.sd t = true → π.F t ⊆ X
  sideB : ∀ t ∈ Ico t0 t1, π.sd t = false → π.F t ⊆ Xᶜ
  hf : recF G X (π.pc t0) = recF G X (π.pc t1)
  hd : recD G X (π.pc t0) = recD G X (π.pc t1)
  width : ∀ T, t0 ≤ T → T ≤ t1 → outCompl G (π.pc T) ≤ k

variable {π t0 t1 p n X G}

/-! ### Ranks -/

omit [Fintype V] [DecidableEq V] in
lemma rk_succ {σ : Bool} {x : ℕ} (hx : t0 ≤ x) (hs : π.sd x = σ) :
    rk π t0 σ (x + 1) = rk π t0 σ x + 1 := by
  unfold rk
  rw [Nat.Ico_succ_right_eq_insert_Ico hx, filter_insert, ite_eq_left hs, card_insert_of_notMem]
  simp

omit [Fintype V] [DecidableEq V] in
lemma rk_le_of_le {σ : Bool} {x y : ℕ} (hxy : x ≤ y) : rk π t0 σ x ≤ rk π t0 σ y :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico_right hxy))

omit [Fintype V] [DecidableEq V] in
lemma rk_lt {σ : Bool} {x y : ℕ} (hx : t0 ≤ x) (hxy : x < y) (hs : π.sd x = σ) :
    rk π t0 σ x < rk π t0 σ y := by
  have h1 := rk_succ (π := π) hx hs
  have h2 := rk_le_of_le (π := π) (t0 := t0) (σ := σ) (show x + 1 ≤ y by omega)
  omega

omit [Fintype V] in
lemma rk_lt_iff {σ : Bool} {x y : ℕ} (hx : t0 ≤ x) (_hy : t0 ≤ y) (hsx : π.sd x = σ)
    (_hsy : π.sd y = σ) : x < y ↔ rk π t0 σ x < rk π t0 σ y := by
  constructor
  · exact fun hxy => rk_lt hx hxy hsx
  · intro hlt
    by_contra hle
    push Not at hle
    have := rk_le_of_le (π := π) (t0 := t0) (σ := σ) hle
    omega

omit [Fintype V] [DecidableEq V] in
lemma Jc_mono {σ : Bool} {c c' : ℕ} (h : c ≤ c') : Jc π t0 t1 p σ c ≤ Jc π t0 t1 p σ c' := by
  apply card_le_card
  intro x hx
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, by omega⟩

namespace Hyp

variable {k : ℕ} (h : Hyp π t0 t1 p n X G k)
include h

lemma blk_le_iff {σ : Bool} {x c : ℕ} (hx : x ∈ Ico t0 t1) (hs : π.sd x = σ) :
    π.blk x ≤ p + c ↔ rk π t0 σ x < Jc π t0 t1 p σ c := by
  obtain ⟨hx0, hx1⟩ := mem_Ico.1 hx
  constructor
  · intro hb
    have h1 := rk_succ (π := π) hx0 hs
    suffices rk π t0 σ (x + 1) ≤ Jc π t0 t1 p σ c by omega
    apply card_le_card
    intro z hz
    rw [mem_filter, mem_Ico] at hz ⊢
    refine ⟨⟨hz.1.1, by omega⟩, hz.2, ?_⟩
    have := h.mono z (mem_Ico.2 ⟨hz.1.1, by omega⟩) x hx (by omega)
    omega
  · intro hlt
    by_contra hb
    push Not at hb
    have : Jc π t0 t1 p σ c ≤ rk π t0 σ x := by
      apply card_le_card
      intro z hz
      rw [mem_filter, mem_Ico] at hz ⊢
      refine ⟨⟨hz.1.1, ?_⟩, hz.2.1⟩
      by_contra hzx
      push Not at hzx
      have := h.mono x hx z (mem_Ico.2 hz.1) hzx
      omega
    omega

lemma lt_iff_blk_lt {e x : ℕ} (he : e ∈ Ico t0 t1) (hx : x ∈ Ico t0 t1)
    (hs : π.sd x ≠ π.sd e) : x < e ↔ π.blk x < π.blk e := by
  constructor
  · intro hlt
    have h1 := h.mono x hx e he hlt.le
    rcases Nat.lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · exact absurd (h.same x hx e he h2) hs
  · intro hlt
    by_contra hle
    push Not at hle
    have := h.mono e he x hx hle
    omega

lemma rk_other {e : ℕ} (he : e ∈ Ico t0 t1) :
    rk π t0 (!π.sd e) e = Jc π t0 t1 p (!π.sd e) (π.blk e - p - 1) := by
  have hbe := h.blk_gt e he
  obtain ⟨he0, he1⟩ := mem_Ico.1 he
  unfold rk Jc
  congr 1
  ext z
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨hz0, hze⟩, hzs⟩
    have hzI : z ∈ Ico t0 t1 := mem_Ico.2 ⟨hz0, by omega⟩
    have hne : π.sd z ≠ π.sd e := by rw [hzs]; cases π.sd e <;> simp
    have := (h.lt_iff_blk_lt he hzI hne).1 hze
    exact ⟨⟨hz0, by omega⟩, hzs, by omega⟩
  · rintro ⟨⟨hz0, hz1⟩, hzs, hzb⟩
    have hzI : z ∈ Ico t0 t1 := mem_Ico.2 ⟨hz0, hz1⟩
    have hne : π.sd z ≠ π.sd e := by rw [hzs]; cases π.sd e <;> simp
    exact ⟨⟨hz0, (h.lt_iff_blk_lt he hzI hne).2 (by omega)⟩, hzs⟩

lemma side_eq {t : ℕ} (ht : t ∈ Ico t0 t1) : side π t0 t1 p (π.blk t - p) = π.sd t := by
  have hbt := h.blk_gt t ht
  have e : p + (π.blk t - p) = π.blk t := by omega
  unfold side
  rw [e]
  cases hst : π.sd t
  · rw [decide_eq_false_iff_not]
    rintro ⟨t', ht', hb, hs'⟩
    have := h.same t' ht' t ht hb
    rw [hs', hst] at this
    exact absurd this (by simp)
  · rw [decide_eq_true_iff]
    exact ⟨t, ht, rfl, hst⟩

/-- The sets `A_i ∪ B_j` are the clusters obtained from `S₀₀` by adding a set of positions
whose two sides are initial segments. -/
lemma set_eq {P : Finset ℕ} {i j : ℕ} (hP : P ⊆ Ico t0 t1)
    (hA : ∀ x ∈ Ico t0 t1, π.sd x = true → (x ∈ P ↔ rk π t0 true x < i))
    (hB : ∀ x ∈ Ico t0 t1, π.sd x = false → (x ∈ P ↔ rk π t0 false x < j)) :
    π.pc t0 ∪ π.un P = As π t0 t1 X i ∪ Bs π t0 t1 X j := by
  have hP' : P = ((Ico t0 t1).filter fun x => π.sd x = true ∧ rk π t0 true x < i) ∪
      ((Ico t0 t1).filter fun x => π.sd x = false ∧ rk π t0 false x < j) := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · intro hx
      have hxI := hP hx
      cases hs : π.sd x
      · exact Or.inr ⟨hxI, rfl, (hB x hxI hs).1 hx⟩
      · exact Or.inl ⟨hxI, rfl, (hA x hxI hs).1 hx⟩
    · rintro (⟨hxI, hs, hr⟩ | ⟨hxI, hs, hr⟩)
      · exact (hA x hxI hs).2 hr
      · exact (hB x hxI hs).2 hr
  rw [hP', π.un_union]
  unfold As Bs
  ext v
  simp only [mem_union, mem_inter, mem_compl]
  by_cases hv : v ∈ X <;> tauto

lemma rect : Rect G X (As π t0 t1 X) (Bs π t0 t1 X) (Jc π t0 t1 p true n)
    (Jc π t0 t1 p false n) := by
  have e0 : As π t0 t1 X 0 ∪ Bs π t0 t1 X 0 = π.pc t0 := by
    rw [← h.set_eq (P := ∅) (empty_subset _) (fun x _ _ => by simp)
      (fun x _ _ => by simp), π.un_empty, union_empty]
  have e1 : As π t0 t1 X (Jc π t0 t1 p true n) ∪ Bs π t0 t1 X (Jc π t0 t1 p false n) =
      π.pc t1 := by
    rw [π.pc_eq h.lt.le]
    refine (h.set_eq subset_rfl ?_ ?_).symm
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply union_subset inter_subset_right
    intro v hv
    obtain ⟨t, ht, hvt⟩ := π.mem_un.1 hv
    rw [mem_filter] at ht
    exact h.sideA t ht.1 ht.2.1 hvt
  · intro j
    apply union_subset inter_subset_right
    intro v hv
    obtain ⟨t, ht, hvt⟩ := π.mem_un.1 hv
    rw [mem_filter] at ht
    exact h.sideB t ht.1 ht.2.1 hvt
  · intro i i' hii' _
    apply union_subset_union subset_rfl
    apply π.un_mono
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, by omega⟩
  · intro j j' hjj' _
    apply union_subset_union subset_rfl
    apply π.un_mono
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, by omega⟩
  · rw [e0, e1]; exact h.hf

lemma rect_hd : recD G X (As π t0 t1 X 0 ∪ Bs π t0 t1 X 0) =
    recD G X (As π t0 t1 X (Jc π t0 t1 p true n) ∪ Bs π t0 t1 X (Jc π t0 t1 p false n)) := by
  have e0 : As π t0 t1 X 0 ∪ Bs π t0 t1 X 0 = π.pc t0 := by
    rw [← h.set_eq (P := ∅) (empty_subset _) (fun x _ _ => by simp)
      (fun x _ _ => by simp), π.un_empty, union_empty]
  have e1 : As π t0 t1 X (Jc π t0 t1 p true n) ∪ Bs π t0 t1 X (Jc π t0 t1 p false n) =
      π.pc t1 := by
    rw [π.pc_eq h.lt.le]
    refine (h.set_eq subset_rfl ?_ ?_).symm
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
  rw [e0, e1]; exact h.hd

lemma bounds : Claim52.Bounds n (side π t0 t1 p) (Jc π t0 t1 p true) (Jc π t0 t1 p false) := by
  -- all positions of the block `p + s` lie on the side of the block
  have key : ∀ s, 1 ≤ s → s ≤ n → ∃ t ∈ Ico t0 t1, π.blk t = p + s ∧
      π.sd t = side π t0 t1 p s ∧ ∀ z ∈ Ico t0 t1, π.blk z = p + s → π.sd z = π.sd t := by
    intro s hs1 hsn
    obtain ⟨t, ht, hbt⟩ := h.surj s hs1 hsn
    refine ⟨t, ht, hbt, ?_, fun z hz hbz => h.same z hz t ht (hbz.trans hbt.symm)⟩
    rw [← h.side_eq ht]
    congr 1
    omega
  have step : ∀ s, 1 ≤ s → s ≤ n → ∀ σ : Bool, side π t0 t1 p s = σ →
      Jc π t0 t1 p (!σ) s = Jc π t0 t1 p (!σ) (s - 1) ∧
        Jc π t0 t1 p σ (s - 1) < Jc π t0 t1 p σ s := by
    intro s hs1 hsn σ hσ
    obtain ⟨t, ht, hbt, hst, hall⟩ := key s hs1 hsn
    constructor
    · unfold Jc
      congr 1
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨hz, hzs, hzb⟩
        refine ⟨hz, hzs, ?_⟩
        by_contra hlt
        have hbz : π.blk z = p + s := by omega
        have := hall z hz hbz
        rw [hzs, hst, hσ] at this
        cases σ <;> simp at this
      · rintro ⟨hz, hzs, hzb⟩
        exact ⟨hz, hzs, by omega⟩
    · apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨t, mem_filter.2 ⟨ht, by rw [hst, hσ], by omega⟩, ?_⟩
        rw [mem_filter]
        rintro ⟨-, -, hb⟩
        omega
      · intro z hz
        rw [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.1, by omega⟩
  constructor
  · intro s hs1 hsn hs
    exact step s hs1 hsn true hs
  · intro s hs1 hsn hs
    have := step s hs1 hsn false hs
    exact ⟨this.1, this.2⟩

/-! ### The conclusions -/

lemma mvI_range {t : ℕ} (ht : t ∈ Ico t0 t1) :
    1 ≤ mvI π t0 t1 p n X G (π.blk t) ∧ mvI π t0 t1 p n X G (π.blk t) ≤ 2 * n + 3 := by
  have h1 := h.blk_gt t ht
  have h2 := h.blk_le t ht
  have hs1 : 1 ≤ π.blk t - p := by omega
  have hsn : π.blk t - p ≤ n := by omega
  unfold mvI mvL
  set β := π.blk t - p
  have k1 : ∀ S : Finset ℕ, Claim52.kap' S β ≤ n := fun S => by
    unfold Claim52.kap'
    apply Finset.sup_le
    intro b hb
    rw [mem_filter] at hb
    simp only [id]
    omega
  unfold Claim52.mv
  split_ifs with hs hA1 hA2 hB1 hB2
  · obtain ⟨hk, -, hkm⟩ := Claim52.kap_le_nb hs1 hA1
    exact ⟨(Minima.mem_spm.1 hkm).1, by omega⟩
  · omega
  · have := k1 (Minima.ssm (Claim52.fA (rA G (As π t0 t1 X) (Bs π t0 t1 X))
      (Jc π t0 t1 p true)) n)
    omega
  · obtain ⟨hk, -, hkm⟩ := Claim52.kap_le_nb hs1 hB1
    exact ⟨(Minima.mem_spm.1 hkm).1, by omega⟩
  · omega
  · have := k1 (Minima.ssm (Claim52.fB (rB G (As π t0 t1 X) (Bs π t0 t1 X))
      (Jc π t0 t1 p false)) n)
    omega

lemma mvI_mono {x y : ℕ} (hx : x ∈ Ico t0 t1) (hy : y ∈ Ico t0 t1) (hxy : x ≤ y)
    (hs : π.sd x = π.sd y) :
    mvI π t0 t1 p n X G (π.blk x) ≤ mvI π t0 t1 p n X G (π.blk y) := by
  have hb := h.bounds
  have h1 := h.blk_gt x hx
  have h2 := h.blk_le y hy
  have h3 := h.mono x hx y hy hxy
  unfold mvI mvL
  apply Claim52.mono hb (by omega) (by omega) (by omega)
  rw [h.side_eq hx, h.side_eq hy, hs]

lemma mvI_single {x y : ℕ} (hx : x ∈ Ico t0 t1) (hy : y ∈ Ico t0 t1)
    (he : mvI π t0 t1 p n X G (π.blk x) = mvI π t0 t1 p n X G (π.blk y)) :
    π.sd x = π.sd y := by
  have hb := h.bounds
  have h1 := h.blk_gt x hx
  have h2 := h.blk_le x hx
  have h3 := h.blk_gt y hy
  have h4 := h.blk_le y hy
  unfold mvI mvL at he
  have := Claim52.single_side hb (by omega) (by omega) (by omega) (by omega) he
  rwa [h.side_eq hx, h.side_eq hy] at this

lemma rA_le {i j : ℕ} (hi : i ≤ Jc π t0 t1 p true n) (hj : j ≤ Jc π t0 t1 p false n) :
    rA G (As π t0 t1 X) (Bs π t0 t1 X) i ≤
      outCompl G (As π t0 t1 X i ∪ Bs π t0 t1 X j) := by
  rw [← h.rect.card_classes_A hi hj]
  exact card_le_card (image_subset_image subset_union_left)

lemma rB_le {i j : ℕ} (hi : i ≤ Jc π t0 t1 p true n) (hj : j ≤ Jc π t0 t1 p false n) :
    rB G (As π t0 t1 X) (Bs π t0 t1 X) j ≤
      outCompl G (As π t0 t1 X i ∪ Bs π t0 t1 X j) := by
  rw [← h.rect.card_classes_B hi hj]
  exact card_le_card (image_subset_image subset_union_right)

lemma card_mv_le :
    ((Ico t0 t1).image fun t => mvI π t0 t1 p n X G (π.blk t)).card ≤ 4 * k + 2 := by
  have hb := h.bounds
  have hsub : ((Ico t0 t1).image fun t => mvI π t0 t1 p n X G (π.blk t)) ⊆
      (Icc 1 n).image (mvL π t0 t1 p n X G) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have h1 := h.blk_gt t ht
    have h2 := h.blk_le t ht
    exact mem_image.2 ⟨π.blk t - p, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  refine (card_le_card hsub).trans ((Claim52.card_moves hb).trans ?_)
  have z : ∀ σ, Jc π t0 t1 p σ 0 = 0 := by
    intro σ
    unfold Jc
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx
    have := h.blk_gt x hx
    omega
  have e0 : As π t0 t1 X 0 ∪ Bs π t0 t1 X 0 = π.pc t0 := by
    rw [← h.set_eq (P := ∅) (empty_subset _) (fun x _ _ => by simp)
      (fun x _ _ => by simp), π.un_empty, union_empty]
  have e1 : As π t0 t1 X (Jc π t0 t1 p true n) ∪ Bs π t0 t1 X (Jc π t0 t1 p false n) =
      π.pc t1 := by
    rw [π.pc_eq h.lt.le]
    refine (h.set_eq subset_rfl ?_ ?_).symm
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
    · intro x hx hs
      simp only [hx, true_iff]
      exact (h.blk_le_iff hx hs).1 (h.blk_le x hx)
  have w0 := h.width t0 le_rfl h.lt.le
  have w1 := h.width t1 h.lt.le le_rfl
  have a0 := h.rA_le (i := 0) (j := 0) (Nat.zero_le _) (Nat.zero_le _)
  have b0 := h.rB_le (i := 0) (j := 0) (Nat.zero_le _) (Nat.zero_le _)
  have a1 := h.rA_le (i := Jc π t0 t1 p true n) (j := Jc π t0 t1 p false n) le_rfl le_rfl
  have b1 := h.rB_le (i := Jc π t0 t1 p true n) (j := Jc π t0 t1 p false n) le_rfl le_rfl
  rw [e0] at a0 b0
  rw [e1] at a1 b1
  simp only [z]
  omega

/-- The width bound along the new order, for a position on side `X`. -/
lemma width_A {e : ℕ} (he : e ∈ Ico t0 t1) (hs : π.sd e = true) :
    outCompl G (π.pc t0 ∪ π.un ((Ico t0 t1).filter fun x =>
      lexR (fun y => mvI π t0 t1 p n X G (π.blk y)) x e ∨ x = e)) ≤ k := by
  have hb := h.bounds
  have R := h.rect
  obtain ⟨he0, he1⟩ := mem_Ico.1 he
  have hbe := h.blk_gt e he
  have hbe' := h.blk_le e he
  have hs1 : 1 ≤ π.blk e - p := by omega
  have hsn : π.blk e - p ≤ n := by omega
  have hside : side π t0 t1 p (π.blk e - p) = true := by rw [h.side_eq he, hs]
  obtain ⟨x0, hx0n, hx0, hr⟩ := Claim52.valid_A (rA := rA G (As π t0 t1 X) (Bs π t0 t1 X))
    (rB := rB G (As π t0 t1 X) (Bs π t0 t1 X)) hb hs1 hsn hside
  set P := (Ico t0 t1).filter fun x =>
    lexR (fun y => mvI π t0 t1 p n X G (π.blk y)) x e ∨ x = e with hPdef
  have hPA : ∀ x ∈ Ico t0 t1, π.sd x = true → (x ∈ P ↔ rk π t0 true x < rk π t0 true e + 1) := by
    intro x hx hxs
    have hx0' := (mem_Ico.1 hx).1
    rw [hPdef, mem_filter, Nat.lt_succ_iff]
    simp only [lexR]
    have hiff : x ≤ e ↔ rk π t0 true x ≤ rk π t0 true e := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, rk_lt_iff hx0' he0 hxs hs]
      constructor
      · rintro (h1 | rfl)
        · exact Or.inl h1
        · exact Or.inr rfl
      · rintro (h1 | h1)
        · exact Or.inl h1
        · right
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h2 | h2
          · have := rk_lt (π := π) hx0' h2 hxs; omega
          · have := rk_lt (π := π) he0 h2 hs; omega
    rw [← hiff]
    constructor
    · rintro ⟨-, (h1 | ⟨-, h1⟩) | rfl⟩
      · by_contra hlt
        push Not at hlt
        have := h.mvI_mono he hx hlt.le (by rw [hs, hxs])
        omega
      · exact h1.le
      · exact le_rfl
    · intro hxe
      refine ⟨hx, ?_⟩
      rcases Nat.lt_or_eq_of_le hxe with hlt | rfl
      · have := h.mvI_mono hx he hxe (by rw [hs, hxs])
        rcases Nat.lt_or_eq_of_le this with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨h1, hlt⟩)
      · exact Or.inr rfl
  have hPB : ∀ x ∈ Ico t0 t1, π.sd x = false →
      (x ∈ P ↔ rk π t0 false x < Jc π t0 t1 p false x0) := by
    intro x hx hxs
    have hbx := h.blk_gt x hx
    have hbx' := h.blk_le x hx
    rw [hPdef, mem_filter, ← h.blk_le_iff hx hxs]
    simp only [lexR]
    have hne : π.sd x ≠ π.sd e := by rw [hxs, hs]; simp
    have hsx : side π t0 t1 p (π.blk x - p) = false := by rw [h.side_eq hx, hxs]
    have key := hx0 (π.blk x - p) (by omega) (by omega) hsx
    unfold mvI at *
    constructor
    · rintro ⟨-, (h1 | ⟨h1, -⟩) | rfl⟩
      · have := key.1 h1; omega
      · exact absurd (h.mvI_single hx he h1) hne
      · exact absurd rfl hne
    · intro hle
      exact ⟨hx, Or.inl (Or.inl (key.2 (by omega)))⟩
  have e1 := h.set_eq (P := P) (filter_subset _ _) hPA hPB
  have e2 : π.pc (e + 1) = As π t0 t1 X (rk π t0 true e + 1) ∪
      Bs π t0 t1 X (rk π t0 false e) := by
    rw [π.pc_eq (by omega : t0 ≤ e + 1)]
    apply h.set_eq (Ico_subset_Ico_right (by omega))
    · intro x hx hxs
      have hx0' := (mem_Ico.1 hx).1
      rw [mem_Ico, Nat.lt_succ_iff]
      constructor
      · rintro ⟨-, hxe⟩
        rcases Nat.lt_or_eq_of_le hxe with h1 | rfl
        · have := rk_lt (π := π) hx0' h1 hxs; omega
        · omega
      · intro hr
        refine ⟨hx0', ?_⟩
        by_contra hlt
        push Not at hlt
        have := rk_lt (π := π) he0 hlt hs
        omega
    · intro x hx hxs
      have hx0' := (mem_Ico.1 hx).1
      have hne : x ≠ e := by rintro rfl; rw [hs] at hxs; exact absurd hxs (by simp)
      rw [mem_Ico, Nat.lt_succ_iff]
      constructor
      · rintro ⟨-, hxe⟩
        exact rk_lt hx0' (lt_of_le_of_ne hxe hne) hxs
      · intro hr
        refine ⟨hx0', ?_⟩
        by_contra hlt
        push Not at hlt
        have := rk_le_of_le (π := π) (t0 := t0) (σ := false) hlt.le
        omega
  have e3 : rk π t0 false e = Jc π t0 t1 p false (π.blk e - p - 1) := by
    have := h.rk_other he
    rw [hs] at this
    exact this
  have hi : rk π t0 true e + 1 ≤ Jc π t0 t1 p true n :=
    Nat.succ_le_of_lt ((h.blk_le_iff he hs).1 hbe')
  have hj : Jc π t0 t1 p false x0 ≤ Jc π t0 t1 p false n := Jc_mono hx0n
  have hj' : rk π t0 false e ≤ Jc π t0 t1 p false n := by
    rw [e3]; exact Jc_mono (by omega)
  have a1 := (R.additive h.rect_hd hi hj).2
  have a2 := (R.additive h.rect_hd hi hj').2
  rw [← e1] at a1
  rw [← e2] at a2
  have hw := h.width (e + 1) (by omega) (by omega)
  rw [e3] at a2
  have : π.blk e - p - 1 = π.blk e - p - 1 := rfl
  omega

/-- The width bound along the new order, for a position on side `Xᶜ`. -/
lemma width_B {e : ℕ} (he : e ∈ Ico t0 t1) (hs : π.sd e = false) :
    outCompl G (π.pc t0 ∪ π.un ((Ico t0 t1).filter fun x =>
      lexR (fun y => mvI π t0 t1 p n X G (π.blk y)) x e ∨ x = e)) ≤ k := by
  have hb := h.bounds
  have R := h.rect
  obtain ⟨he0, he1⟩ := mem_Ico.1 he
  have hbe := h.blk_gt e he
  have hbe' := h.blk_le e he
  have hs1 : 1 ≤ π.blk e - p := by omega
  have hsn : π.blk e - p ≤ n := by omega
  have hside : side π t0 t1 p (π.blk e - p) = false := by rw [h.side_eq he, hs]
  obtain ⟨x0, hx0n, hx0, hr⟩ := Claim52.valid_B (rA := rA G (As π t0 t1 X) (Bs π t0 t1 X))
    (rB := rB G (As π t0 t1 X) (Bs π t0 t1 X)) hb hs1 hsn hside
  set P := (Ico t0 t1).filter fun x =>
    lexR (fun y => mvI π t0 t1 p n X G (π.blk y)) x e ∨ x = e with hPdef
  have hPB : ∀ x ∈ Ico t0 t1, π.sd x = false →
      (x ∈ P ↔ rk π t0 false x < rk π t0 false e + 1) := by
    intro x hx hxs
    have hx0' := (mem_Ico.1 hx).1
    rw [hPdef, mem_filter, Nat.lt_succ_iff]
    simp only [lexR]
    have hiff : x ≤ e ↔ rk π t0 false x ≤ rk π t0 false e := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, rk_lt_iff hx0' he0 hxs hs]
      constructor
      · rintro (h1 | rfl)
        · exact Or.inl h1
        · exact Or.inr rfl
      · rintro (h1 | h1)
        · exact Or.inl h1
        · right
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h2 | h2
          · have := rk_lt (π := π) hx0' h2 hxs; omega
          · have := rk_lt (π := π) he0 h2 hs; omega
    rw [← hiff]
    constructor
    · rintro ⟨-, (h1 | ⟨-, h1⟩) | rfl⟩
      · by_contra hlt
        push Not at hlt
        have := h.mvI_mono he hx hlt.le (by rw [hs, hxs])
        omega
      · exact h1.le
      · exact le_rfl
    · intro hxe
      refine ⟨hx, ?_⟩
      rcases Nat.lt_or_eq_of_le hxe with hlt | rfl
      · have := h.mvI_mono hx he hxe (by rw [hs, hxs])
        rcases Nat.lt_or_eq_of_le this with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨h1, hlt⟩)
      · exact Or.inr rfl
  have hPA : ∀ x ∈ Ico t0 t1, π.sd x = true →
      (x ∈ P ↔ rk π t0 true x < Jc π t0 t1 p true x0) := by
    intro x hx hxs
    have hbx := h.blk_gt x hx
    have hbx' := h.blk_le x hx
    rw [hPdef, mem_filter, ← h.blk_le_iff hx hxs]
    simp only [lexR]
    have hne : π.sd x ≠ π.sd e := by rw [hxs, hs]; simp
    have hsx : side π t0 t1 p (π.blk x - p) = true := by rw [h.side_eq hx, hxs]
    have key := hx0 (π.blk x - p) (by omega) (by omega) hsx
    unfold mvI at *
    constructor
    · rintro ⟨-, (h1 | ⟨h1, -⟩) | rfl⟩
      · have := key.1 h1; omega
      · exact absurd (h.mvI_single hx he h1) hne
      · exact absurd rfl hne
    · intro hle
      exact ⟨hx, Or.inl (Or.inl (key.2 (by omega)))⟩
  have e1 := h.set_eq (P := P) (filter_subset _ _) hPA hPB
  have e2 : π.pc (e + 1) = As π t0 t1 X (rk π t0 true e) ∪
      Bs π t0 t1 X (rk π t0 false e + 1) := by
    rw [π.pc_eq (by omega : t0 ≤ e + 1)]
    apply h.set_eq (Ico_subset_Ico_right (by omega))
    · intro x hx hxs
      have hx0' := (mem_Ico.1 hx).1
      have hne : x ≠ e := by rintro rfl; rw [hs] at hxs; exact absurd hxs (by simp)
      rw [mem_Ico, Nat.lt_succ_iff]
      constructor
      · rintro ⟨-, hxe⟩
        exact rk_lt hx0' (lt_of_le_of_ne hxe hne) hxs
      · intro hr
        refine ⟨hx0', ?_⟩
        by_contra hlt
        push Not at hlt
        have := rk_le_of_le (π := π) (t0 := t0) (σ := true) hlt.le
        omega
    · intro x hx hxs
      have hx0' := (mem_Ico.1 hx).1
      rw [mem_Ico, Nat.lt_succ_iff]
      constructor
      · rintro ⟨-, hxe⟩
        rcases Nat.lt_or_eq_of_le hxe with h1 | rfl
        · have := rk_lt (π := π) hx0' h1 hxs; omega
        · omega
      · intro hr
        refine ⟨hx0', ?_⟩
        by_contra hlt
        push Not at hlt
        have := rk_lt (π := π) he0 hlt hs
        omega
  have e3 : rk π t0 true e = Jc π t0 t1 p true (π.blk e - p - 1) := by
    have := h.rk_other he
    rw [hs] at this
    exact this
  have hj : rk π t0 false e + 1 ≤ Jc π t0 t1 p false n :=
    Nat.succ_le_of_lt ((h.blk_le_iff he hs).1 hbe')
  have hi : Jc π t0 t1 p true x0 ≤ Jc π t0 t1 p true n := Jc_mono hx0n
  have hi' : rk π t0 true e ≤ Jc π t0 t1 p true n := by
    rw [e3]; exact Jc_mono (by omega)
  have a1 := (R.additive h.rect_hd hi hj).2
  have a2 := (R.additive h.rect_hd hi' hj).2
  rw [← e1] at a1
  rw [← e2] at a2
  have hw := h.width (e + 1) (by omega) (by omega)
  rw [e3] at a2
  omega

lemma new_width {e : ℕ} (he : e ∈ Ico t0 t1) :
    outCompl G (π.pc t0 ∪ π.un ((Ico t0 t1).filter fun x =>
      lexR (fun y => mvI π t0 t1 p n X G (π.blk y)) x e ∨ x = e)) ≤ k := by
  cases hs : π.sd e
  · exact h.width_B he hs
  · exact h.width_A he hs

end Hyp

end Iv

end CwApprox
