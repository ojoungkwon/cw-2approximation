import CwApprox.Records
import CwApprox.Hier

/-!
# Class encodings (Lemma 6.2)

A layout with ordered children is given by its clusters `H` and a function `left` choosing the
left child `left t` of every internal cluster `t` (the right child is `t \ left t`).

A class encoding with `w` labels assigns to each cluster `t` and each `x ∈ t` the label of `x`
at `t`, maps `φ t b` from the labels at the left (`b = true`) or right child to the labels at
`t`, and adjacency tables `M t`.  The labels satisfy `ℓ_t(x) = φ_{t,i}(ℓ_{t_i}(x))`; the labels at
the leaves are the initial labels `ℓ(x)`.  (We keep the labels at all clusters as part of the
data: they are determined by the initial labels and the maps, so this is the same notion as the
recursive definition of the paper.)  The encoded graph is `G` when, for every internal cluster
`t`, the table `M t` gives the adjacency between the left and the right child of `t`; since `t`
ranges over all internal clusters, this covers each pair of vertices exactly at their lowest
common ancestor.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `left` chooses the left child of every internal cluster of `H`. -/
def OrderedChildren (H : Finset (Finset V)) (left : Finset V → Finset V) : Prop :=
  ∀ t ∈ H, 1 < t.card → left t ∈ H ∧ t \ left t ∈ H ∧ left t ⊆ t ∧ (left t).Nonempty ∧
    (t \ left t).Nonempty

/-- The child of `t` containing `x`. -/
def childOf (left : Finset V → Finset V) (t : Finset V) (x : V) : Finset V :=
  if x ∈ left t then left t else t \ left t

/-- A class encoding of `G` with `w` labels on a layout with ordered children. -/
structure ClassEnc (G : SimpleGraph V) (H : Finset (Finset V)) (left : Finset V → Finset V)
    (w : ℕ) where
  /-- The label of `x` at the cluster `t`. -/
  lab : Finset V → V → Fin w
  /-- The map from the labels at the left (`true`) or right (`false`) child of `t`. -/
  φ : Finset V → Bool → Fin w → Fin w
  /-- The adjacency table at `t`. -/
  M : Finset V → Fin w → Fin w → Bool
  cons : ∀ t ∈ H, 1 < t.card → ∀ x ∈ t,
    lab t x = φ t (decide (x ∈ left t)) (lab (childOf left t x) x)
  edges : ∀ t ∈ H, 1 < t.card → ∀ x ∈ left t, ∀ y ∈ t \ left t,
    (G.Adj x y ↔ M t (lab (left t) x) (lab (t \ left t) y) = true)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset (Finset V)}
  {left : Finset V → Finset V}

omit [Fintype V] in
lemma OrderedChildren.disj (_hl : OrderedChildren H left) {t : Finset V} (_ht : t ∈ H)
    (_hc : 1 < t.card) : Disjoint (left t) (t \ left t) := disjoint_sdiff

omit [Fintype V] in
lemma OrderedChildren.union (hl : OrderedChildren H left) {t : Finset V} (ht : t ∈ H)
    (hc : 1 < t.card) : left t ∪ (t \ left t) = t :=
  union_sdiff_of_subset (hl t ht hc).2.2.1

/-- A smallest cluster containing two vertices separates them into its two children. -/
lemma exists_lca (hH : IsHier univ H) (hl : OrderedChildren H left) {x z : V} (hxz : x ≠ z) :
    ∃ t ∈ H, 1 < t.card ∧ x ∈ t ∧ z ∈ t ∧ ∀ c ∈ H, x ∈ c → z ∈ c → t ⊆ c ∧
      ((x ∈ left t ∧ z ∈ t \ left t) ∨ (z ∈ left t ∧ x ∈ t \ left t)) := by
  have hne : (H.filter fun c => x ∈ c ∧ z ∈ c).Nonempty :=
    ⟨univ, mem_filter.2 ⟨hH.top_mem, mem_univ _, mem_univ _⟩⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter] at ht
  obtain ⟨htH, hxt, hzt⟩ := ht
  have hc : 1 < t.card := one_lt_card.2 ⟨x, hxt, z, hzt, hxz⟩
  have hsub : ∀ c ∈ H, x ∈ c → z ∈ c → t ⊆ c := by
    intro c hcH hxc hzc
    rcases hH.laminar t htH c hcH with h | h | h
    · exact h
    · have := hmin c (mem_filter.2 ⟨hcH, hxc, hzc⟩)
      have := Finset.eq_of_subset_of_card_le h this
      rw [this]
    · exact absurd (mem_inter.2 ⟨hxt, hxc⟩) (by rw [disjoint_iff_inter_eq_empty.1 h]; simp)
  obtain ⟨hlH, hrH, hlt, -, -⟩ := hl t htH hc
  have hsplit : ¬ (x ∈ left t ∧ z ∈ left t) ∧ ¬ (x ∈ t \ left t ∧ z ∈ t \ left t) := by
    constructor
    · rintro ⟨h1, h2⟩
      have := hsub (left t) hlH h1 h2
      have := card_le_card this
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hlt, fun e => by
        obtain ⟨y, hy⟩ := (hl t htH hc).2.2.2.2
        rw [mem_sdiff, e] at hy
        exact hy.2 hy.1⟩)
      omega
    · rintro ⟨h1, h2⟩
      have := hsub (t \ left t) hrH h1 h2
      have := card_le_card this
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨(sdiff_subset : t \ left t ⊆ t), fun e => by
        obtain ⟨y, hy⟩ := (hl t htH hc).2.2.2.1
        have h1 : y ∈ t := hlt hy
        rw [← e] at h1
        exact (mem_sdiff.1 h1).2 hy⟩)
      omega
  refine ⟨t, htH, hc, hxt, hzt, fun c hcH hxc hzc => ⟨hsub c hcH hxc hzc, ?_⟩⟩
  by_cases hxl : x ∈ left t
  · left
    refine ⟨hxl, mem_sdiff.2 ⟨hzt, fun hzl => hsplit.1 ⟨hxl, hzl⟩⟩⟩
  · right
    have hzl : z ∈ left t := by
      by_contra hzl
      exact hsplit.2 ⟨mem_sdiff.2 ⟨hxt, hxl⟩, mem_sdiff.2 ⟨hzt, hzl⟩⟩
    exact ⟨hzl, mem_sdiff.2 ⟨hxt, hxl⟩⟩

/-- A cluster below an internal cluster `t` lies in one of its children. -/
lemma sub_child (hH : IsHier univ H) (hl : OrderedChildren H left) {t S : Finset V}
    (ht : t ∈ H) (hc : 1 < t.card) (hS : S ∈ H) (hSt : S ⊂ t) :
    S ⊆ left t ∨ S ⊆ t \ left t :=
  hH.subset_child (hl t ht hc).1 (hl t ht hc).2.1 (hl.union ht hc) hS hSt

namespace ClassEnc

variable {w : ℕ} (E : ClassEnc G H left w)

omit [DecidableRel G.Adj] in
/-- Equal labels at a cluster stay equal at every larger cluster. -/
lemma lab_up (hH : IsHier univ H) (hl : OrderedChildren H left) {S : Finset V} (hS : S ∈ H)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : E.lab S x = E.lab S y) :
    ∀ n, ∀ c ∈ H, c.card = n → S ⊆ c → E.lab c x = E.lab c y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn hSc
  by_cases he : S = c
  · subst he; exact hxy
  · have hSc' : S ⊂ c := Finset.ssubset_iff_subset_ne.2 ⟨hSc, he⟩
    have hcc : 1 < c.card := lt_of_le_of_lt (hH.card_pos hS) (card_lt_card hSc')
    obtain ⟨hlH, hrH, -, -, -⟩ := hl c hc hcc
    rw [E.cons c hc hcc x (hSc hx), E.cons c hc hcc y (hSc hy)]
    rcases sub_child hH hl hc hcc hS hSc' with h | h
    · have hxl : x ∈ left c := h hx
      have hyl : y ∈ left c := h hy
      simp only [childOf, hxl, hyl, ite_true, decide_true]
      rw [ih _ (hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(hl c hc hcc).2.2.1,
        fun e => by obtain ⟨u, hu⟩ := (hl c hc hcc).2.2.2.2; rw [e] at hu; simp at hu⟩))
        (left c) hlH rfl h]
    · have hxl : x ∉ left c := (mem_sdiff.1 (h hx)).2
      have hyl : y ∉ left c := (mem_sdiff.1 (h hy)).2
      simp only [childOf, hxl, hyl, ite_false, decide_false]
      rw [ih _ (hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨(sdiff_subset : c \ left c ⊆ c), fun e => by
          obtain ⟨u, hu⟩ := (hl c hc hcc).2.2.2.1
          have h1 : u ∈ c := (hl c hc hcc).2.2.1 hu
          rw [← e] at h1
          exact (mem_sdiff.1 h1).2 hu⟩)) (c \ left c) hrH rfl h]

/-- Equal labels at a cluster mean equal external neighbourhoods. -/
lemma extNbhd_eq (hH : IsHier univ H) (hl : OrderedChildren H left) {S : Finset V}
    (hS : S ∈ H) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : E.lab S x = E.lab S y) :
    extNbhd G S x = extNbhd G S y := by
  rw [extNbhd_eq_iff]
  intro z hz
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  obtain ⟨t, ht, hc, hxt, hzt, hmin⟩ := exists_lca hH hl hxz
  -- `S` lies strictly below `t`
  have hSt : S ⊂ t := by
    rcases hH.laminar S hS t ht with h | h | h
    · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hz (e ▸ hzt)⟩
    · exfalso; exact hz (h hzt)
    · exact absurd (mem_inter.2 ⟨hx, hxt⟩) (by rw [disjoint_iff_inter_eq_empty.1 h]; simp)
  obtain ⟨hlH, hrH, -, -, -⟩ := hl t ht hc
  have hside := (hmin t ht hxt hzt).2
  rcases sub_child hH hl ht hc hS hSt with h | h
  · -- `x, y` in the left child, `z` in the right child
    have hzr : z ∈ t \ left t := by
      rcases hside with ⟨-, hzr⟩ | ⟨-, hxr⟩
      · exact hzr
      · exact absurd (h hx) (mem_sdiff.1 hxr).2
    have hl' := E.lab_up hH hl hS hx hy hxy _ (left t) hlH rfl h
    rw [E.edges t ht hc x (h hx) z hzr, E.edges t ht hc y (h hy) z hzr, hl']
  · have hzl : z ∈ left t := by
      rcases hside with ⟨hxl, -⟩ | ⟨hzl, -⟩
      · exact absurd hxl (mem_sdiff.1 (h hx)).2
      · exact hzl
    have hr' := E.lab_up hH hl hS hx hy hxy _ (t \ left t) hrH rfl h
    rw [G.adj_comm x z, G.adj_comm y z, E.edges t ht hc z hzl x (h hx),
      E.edges t ht hc z hzl y (h hy), hr']

end ClassEnc

/-- An injection from a set of size at most `w` into `Fin w`. -/
lemma exists_injOn_fin {α : Type*} (s : Finset α) {w : ℕ} (hw : 1 ≤ w) (h : s.card ≤ w) :
    ∃ f : α → Fin w, Set.InjOn f s := by
  classical
  · refine ⟨fun a => if ha : a ∈ s then Fin.castLE h (s.equivFin ⟨a, ha⟩) else ⟨0, by omega⟩,
      fun a ha b hb hab => ?_⟩
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dite_eq_left] at hab
    have := s.equivFin.injective (Fin.castLE_injective h hab)
    exact congrArg Subtype.val this

/-- **Lemma 6.2.** For `w ≥ 1`, a layout with ordered children has width at most `w` if and only
if `G` admits a class encoding on it with `w` labels. -/
theorem width_le_iff_classEnc (hH : IsHier univ H) (hl : OrderedChildren H left) {w : ℕ}
    (hw : 1 ≤ w) :
    (∀ t ∈ H, outCompl G t ≤ w) ↔ Nonempty (ClassEnc G H left w) := by
  constructor
  · intro hwid
    -- codes of the classes at each cluster
    have hcode : ∀ t : Finset V, ∃ f : Finset V → Fin w,
        t ∈ H → Set.InjOn f (t.image (extNbhd G t)) := by
      intro t
      by_cases ht : t ∈ H
      · obtain ⟨f, hf⟩ := exists_injOn_fin (t.image (extNbhd G t)) hw (hwid t ht)
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun _ => ⟨0, hw⟩, fun h => absurd h ht⟩
    choose code hcode using hcode
    let lab : Finset V → V → Fin w := fun t x => code t (extNbhd G t x)
    have hlab : ∀ t ∈ H, ∀ x ∈ t, ∀ y ∈ t, (lab t x = lab t y ↔
        extNbhd G t x = extNbhd G t y) := by
      intro t ht x hx y hy
      constructor
      · intro h
        exact hcode t ht (mem_coe.2 (mem_image_of_mem _ hx)) (mem_coe.2 (mem_image_of_mem _ hy)) h
      · intro h
        show code t _ = code t _
        rw [h]
    let child : Finset V → Bool → Finset V := fun t b => if b then left t else t \ left t
    classical
    let φ : Finset V → Bool → Fin w → Fin w := fun t b l =>
      if h : ∃ x ∈ child t b, lab (child t b) x = l then lab t h.choose else ⟨0, hw⟩
    let M : Finset V → Fin w → Fin w → Bool := fun t l₁ l₂ =>
      decide (∃ x ∈ left t, ∃ y ∈ t \ left t, lab (left t) x = l₁ ∧ lab (t \ left t) y = l₂ ∧
        G.Adj x y)
    refine ⟨⟨lab, φ, M, ?_, ?_⟩⟩
    · intro t ht hc x hx
      obtain ⟨hlH, hrH, hlt, -, -⟩ := hl t ht hc
      have hcx : childOf left t x = child t (decide (x ∈ left t)) := by
        by_cases hxl : x ∈ left t <;> simp [childOf, child, hxl]
      rw [hcx]
      set c := child t (decide (x ∈ left t)) with hcdef
      have hcH : c ∈ H := by by_cases hxl : x ∈ left t <;> simp [hcdef, child, hxl, hlH, hrH]
      have hct : c ⊆ t := by
        by_cases hxl : x ∈ left t <;> simp [hcdef, child, hxl, hlt, sdiff_subset]
      have hxc : x ∈ c := by
        by_cases hxl : x ∈ left t <;> simp [hcdef, child, hxl, hx]
      have hex : ∃ x' ∈ c, lab c x' = lab c x := ⟨x, hxc, rfl⟩
      show lab t x = (if h : ∃ x' ∈ c, lab c x' = lab c x then lab t h.choose else ⟨0, hw⟩)
      rw [dite_eq_left hex]
      obtain ⟨hmem, hlab'⟩ := hex.choose_spec
      have e1 := (hlab c hcH _ hmem x hxc).1 hlab'
      symm
      rw [hlab t ht _ (hct hmem) x hx, extNbhd_mono_eq (G := G) hct, extNbhd_mono_eq (G := G) hct,
        e1]
    · intro t ht hc x hx y hy
      obtain ⟨hlH, hrH, hlt, -, -⟩ := hl t ht hc
      show G.Adj x y ↔ decide _ = true
      rw [decide_eq_true_iff]
      constructor
      · intro h
        exact ⟨x, hx, y, hy, rfl, rfl, h⟩
      · rintro ⟨x', hx', y', hy', hlx, hly, hadj⟩
        have ex := (hlab (left t) hlH x' hx' x hx).1 hlx
        have ey := (hlab (t \ left t) hrH y' hy' y hy).1 hly
        have hy'l : y' ∉ left t := (mem_sdiff.1 hy').2
        have hxr : x ∉ t \ left t := fun h => (mem_sdiff.1 h).2 hx
        have h1 := ((extNbhd_eq_iff (G := G)).1 ex y' hy'l).1 hadj
        have h2 := ((extNbhd_eq_iff (G := G)).1 ey x hxr).1 h1.symm
        exact h2.symm
  · rintro ⟨E⟩ t ht
    unfold outCompl
    calc (t.image (extNbhd G t)).card ≤ (t.image (E.lab t)).card := by
          apply card_image_le_of_factor
          intro x hx y hy hxy
          exact E.extNbhd_eq hH hl ht hx hy hxy
      _ ≤ (univ : Finset (Fin w)).card := card_le_card (subset_univ _)
      _ = w := by simp

end CwApprox
