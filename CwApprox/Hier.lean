import CwApprox.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Hierarchies: basic API

Operations on families of clusters of rooted full binary trees:
subtrees, joining two trees under a new root, restriction to a set of leaves
(suppressing nodes with one child), and substitution of a subtree.
We also record how the number of minimal mixed nodes behaves under these operations.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Mixed sets -/

omit [Fintype V] in
lemma Mixed.mono {C L M : Finset V} (h : Mixed C L) (hLM : L ⊆ M) : Mixed C M :=
  ⟨h.1.mono (inter_subset_inter_right hLM), h.2.mono (sdiff_subset_sdiff hLM le_rfl)⟩

omit [Fintype V] in
lemma not_mixed_of_subset {C L : Finset V} (h : L ⊆ C) : ¬ Mixed C L := by
  rintro ⟨-, x, hx⟩
  simp only [mem_sdiff] at hx
  exact hx.2 (h hx.1)

omit [Fintype V] in
lemma not_mixed_of_disjoint {C L : Finset V} (h : Disjoint L C) : ¬ Mixed C L := by
  rintro ⟨⟨x, hx⟩, -⟩
  rw [mem_inter] at hx
  exact disjoint_left.1 h hx.1 hx.2

omit [Fintype V] in
lemma mixed_iff {C X : Finset V} : Mixed C X ↔ (∃ x ∈ X, x ∈ C) ∧ (∃ y ∈ X, y ∉ C) := by
  simp only [Mixed, Finset.Nonempty, mem_inter, mem_sdiff]

lemma mixed_compl {C L : Finset V} : Mixed Cᶜ L ↔ Mixed C L := by
  unfold Mixed
  rw [sdiff_eq_inter_compl, compl_compl, ← sdiff_eq_inter_compl]
  exact And.comm

lemma minMixed_compl (H : Finset (Finset V)) (C : Finset V) : minMixed H Cᶜ = minMixed H C := by
  unfold minMixed
  simp only [mixed_compl]

lemma hcount_compl (H : Finset (Finset V)) (C : Finset V) : hcount H Cᶜ = hcount H C := by
  unfold hcount; rw [minMixed_compl]

lemma mem_minMixed {H : Finset (Finset V)} {C L : Finset V} :
    L ∈ minMixed H C ↔ L ∈ H ∧ Mixed C L ∧ ∀ M ∈ H, M ⊂ L → ¬ Mixed C M := by
  simp [minMixed]

/-- A family none of whose members is `C`-mixed has no minimal `C`-mixed member. -/
lemma hcount_eq_zero_of_forall {H : Finset (Finset V)} {C : Finset V}
    (h : ∀ L ∈ H, ¬ Mixed C L) : hcount H C = 0 := by
  unfold hcount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro L hL
  rw [mem_minMixed] at hL
  exact h L hL.1 hL.2.1

namespace IsHier

variable {S : Finset V} {H : Finset (Finset V)}

omit [Fintype V] in
lemma nested_of_not_disjoint (h : IsHier S H) {L M : Finset V} (hL : L ∈ H) (hM : M ∈ H)
    (hLM : ¬ Disjoint L M) : L ⊆ M ∨ M ⊆ L := by
  rcases h.laminar L hL M hM with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 hLM

omit [Fintype V] in
lemma nested_of_mem (h : IsHier S H) {L M : Finset V} (hL : L ∈ H) (hM : M ∈ H) {x : V}
    (hxL : x ∈ L) (hxM : x ∈ M) : L ⊆ M ∨ M ⊆ L :=
  h.nested_of_not_disjoint hL hM (not_disjoint_iff.2 ⟨x, hxL, hxM⟩)

omit [Fintype V] in
lemma S_nonempty (h : IsHier S H) : S.Nonempty := h.nonempty S h.top_mem

omit [Fintype V] in
/-- Every member of `H` strictly inside `L = L₁ ⊔ L₂` (with `L₁, L₂ ∈ H`) lies inside `L₁` or
inside `L₂`. -/
lemma subset_child (h : IsHier S H) {L L₁ L₂ M : Finset V} (hL₁ : L₁ ∈ H) (hL₂ : L₂ ∈ H)
    (hu : L₁ ∪ L₂ = L) (hM : M ∈ H) (hML : M ⊂ L) : M ⊆ L₁ ∨ M ⊆ L₂ := by
  rcases h.laminar M hM L₁ hL₁ with h1 | h1 | h1
  · exact Or.inl h1
  · rcases h.laminar M hM L₂ hL₂ with h2 | h2 | h2
    · exact Or.inr h2
    · exact absurd (hu ▸ union_subset h1 h2) hML.2
    · left
      intro x hx
      have hx' : x ∈ L₁ ∪ L₂ := hu ▸ hML.1 hx
      rcases mem_union.1 hx' with h3 | h3
      · exact h3
      · exact absurd h3 (disjoint_left.1 h2 hx)
  · right
    intro x hx
    have hx' : x ∈ L₁ ∪ L₂ := hu ▸ hML.1 hx
    rcases mem_union.1 hx' with h3 | h3
    · exact absurd h3 (disjoint_left.1 h1 hx)
    · exact h3

omit [Fintype V] in
lemma _root_.CwApprox.ssubset_union_left_of {L₁ L₂ : Finset V} (hne : L₂.Nonempty)
    (hd : Disjoint L₁ L₂) : L₁ ⊂ L₁ ∪ L₂ := by
  obtain ⟨y, hy⟩ := hne
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun he => ?_⟩
  have : y ∈ L₁ := he ▸ mem_union_right _ hy
  exact disjoint_left.1 hd this hy

omit [Fintype V] in
lemma _root_.CwApprox.ssubset_union_right_of {L₁ L₂ : Finset V} (hne : L₁.Nonempty)
    (hd : Disjoint L₁ L₂) : L₂ ⊂ L₁ ∪ L₂ := by
  rw [union_comm]
  exact ssubset_union_left_of hne hd.symm

omit [Fintype V] in
lemma ssubset_of_child_left {L₁ L₂ : Finset V} (h : IsHier S H) (hL₂ : L₂ ∈ H)
    (hd : Disjoint L₁ L₂) : L₁ ⊂ L₁ ∪ L₂ :=
  ssubset_union_left_of (h.nonempty L₂ hL₂) hd

omit [Fintype V] in
lemma ssubset_of_child_right {L₁ L₂ : Finset V} (h : IsHier S H) (hL₁ : L₁ ∈ H)
    (hd : Disjoint L₁ L₂) : L₂ ⊂ L₁ ∪ L₂ :=
  ssubset_union_right_of (h.nonempty L₁ hL₁) hd

omit [Fintype V] in
/-- Members of `H` lie in `S`, and a member equal to... -/
lemma card_pos (h : IsHier S H) {L : Finset V} (hL : L ∈ H) : 0 < L.card :=
  Finset.card_pos.2 (h.nonempty L hL)

omit [Fintype V] in
/-- Two members of `H` with a common element and the same cardinality coincide. -/
lemma eq_of_mem_of_card_le (_h : IsHier S H) {L M : Finset V} (_hL : L ∈ H) (_hM : M ∈ H) {x : V}
    (_hxL : x ∈ L) (_hxM : x ∈ M) (hc : L.card ≤ M.card) : M ⊆ L → L = M := by
  intro hML
  exact (eq_of_subset_of_card_le hML hc).symm

/-! ### Subtrees -/

omit [Fintype V] in
/-- The subtree rooted at a cluster `L`. -/
lemma sub (h : IsHier S H) {L : Finset V} (hL : L ∈ H) : IsHier L (H.filter (· ⊆ L)) where
  top_mem := mem_filter.2 ⟨hL, subset_rfl⟩
  subset_top M hM := (mem_filter.1 hM).2
  singleton_mem v hv := mem_filter.2 ⟨h.singleton_mem v (h.subset_top L hL hv),
    singleton_subset_iff.2 hv⟩
  nonempty M hM := h.nonempty M (mem_filter.1 hM).1
  laminar M hM N hN := h.laminar M (mem_filter.1 hM).1 N (mem_filter.1 hN).1
  binary M hM hc := by
    obtain ⟨M₁, hM₁, M₂, hM₂, hd, hu⟩ := h.binary M (mem_filter.1 hM).1 hc
    have hMs := (mem_filter.1 hM).2
    refine ⟨M₁, mem_filter.2 ⟨hM₁, ?_⟩, M₂, mem_filter.2 ⟨hM₂, ?_⟩, hd, hu⟩
    · exact (hu ▸ subset_union_left).trans hMs
    · exact (hu ▸ subset_union_right).trans hMs

/-! ### Joining two trees under a new root -/

/-- The family of clusters of the tree obtained by joining two trees under a new root. -/
def join (H₁ H₂ : Finset (Finset V)) (S₁ S₂ : Finset V) : Finset (Finset V) :=
  insert (S₁ ∪ S₂) (H₁ ∪ H₂)

omit [Fintype V] in
lemma join_spec {S₁ S₂ : Finset V} {H₁ H₂ : Finset (Finset V)} (h₁ : IsHier S₁ H₁)
    (h₂ : IsHier S₂ H₂) (hd : Disjoint S₁ S₂) : IsHier (S₁ ∪ S₂) (join H₁ H₂ S₁ S₂) where
  top_mem := mem_insert_self _ _
  subset_top L hL := by
    rcases mem_insert.1 hL with rfl | hL
    · exact subset_rfl
    rcases mem_union.1 hL with hL | hL
    · exact (h₁.subset_top L hL).trans subset_union_left
    · exact (h₂.subset_top L hL).trans subset_union_right
  singleton_mem v hv := by
    rcases mem_union.1 hv with hv | hv
    · exact mem_insert_of_mem (mem_union_left _ (h₁.singleton_mem v hv))
    · exact mem_insert_of_mem (mem_union_right _ (h₂.singleton_mem v hv))
  nonempty L hL := by
    rcases mem_insert.1 hL with rfl | hL
    · exact h₁.S_nonempty.mono subset_union_left
    rcases mem_union.1 hL with hL | hL
    · exact h₁.nonempty L hL
    · exact h₂.nonempty L hL
  laminar L hL M hM := by
    have key : ∀ L ∈ H₁ ∪ H₂, L ⊆ S₁ ∪ S₂ := by
      intro L hL
      rcases mem_union.1 hL with hL | hL
      · exact (h₁.subset_top L hL).trans subset_union_left
      · exact (h₂.subset_top L hL).trans subset_union_right
    rcases mem_insert.1 hL with rfl | hL'
    · rcases mem_insert.1 hM with rfl | hM'
      · exact Or.inl subset_rfl
      · exact Or.inr (Or.inl (key M hM'))
    rcases mem_insert.1 hM with rfl | hM'
    · exact Or.inl (key L hL')
    rcases mem_union.1 hL' with hL1 | hL2 <;> rcases mem_union.1 hM' with hM1 | hM2
    · exact h₁.laminar L hL1 M hM1
    · exact Or.inr (Or.inr (disjoint_of_subset_left (h₁.subset_top L hL1)
        (disjoint_of_subset_right (h₂.subset_top M hM2) hd)))
    · exact Or.inr (Or.inr (disjoint_of_subset_left (h₂.subset_top L hL2)
        (disjoint_of_subset_right (h₁.subset_top M hM1) hd.symm)))
    · exact h₂.laminar L hL2 M hM2
  binary L hL hc := by
    rcases mem_insert.1 hL with rfl | hL'
    · exact ⟨S₁, mem_insert_of_mem (mem_union_left _ h₁.top_mem), S₂,
        mem_insert_of_mem (mem_union_right _ h₂.top_mem), hd, rfl⟩
    rcases mem_union.1 hL' with hL1 | hL2
    · obtain ⟨L₁, h1, L₂, h2, hd', hu⟩ := h₁.binary L hL1 hc
      exact ⟨L₁, mem_insert_of_mem (mem_union_left _ h1), L₂,
        mem_insert_of_mem (mem_union_left _ h2), hd', hu⟩
    · obtain ⟨L₁, h1, L₂, h2, hd', hu⟩ := h₂.binary L hL2 hc
      exact ⟨L₁, mem_insert_of_mem (mem_union_right _ h1), L₂,
        mem_insert_of_mem (mem_union_right _ h2), hd', hu⟩

omit [Fintype V] in
lemma mem_join {H₁ H₂ : Finset (Finset V)} {S₁ S₂ L : Finset V} :
    L ∈ join H₁ H₂ S₁ S₂ ↔ L = S₁ ∪ S₂ ∨ L ∈ H₁ ∨ L ∈ H₂ := by
  simp [join]

omit [Fintype V] in
/-- Every hierarchy on a ground set `S` consists of subsets of `S`; the top is not in a
hierarchy on a disjoint nonempty ground set. -/
lemma top_not_mem_left {S₁ S₂ : Finset V} {H₁ H₂ : Finset (Finset V)} (h₁ : IsHier S₁ H₁)
    (h₂ : IsHier S₂ H₂) (hd : Disjoint S₁ S₂) : S₁ ∪ S₂ ∉ H₁ := by
  intro hm
  have := h₁.subset_top _ hm
  obtain ⟨y, hy⟩ := h₂.S_nonempty
  exact disjoint_left.1 hd (this (mem_union_right _ hy)) hy

omit [Fintype V] in
lemma top_not_mem_right {S₁ S₂ : Finset V} {H₁ H₂ : Finset (Finset V)} (h₁ : IsHier S₁ H₁)
    (h₂ : IsHier S₂ H₂) (hd : Disjoint S₁ S₂) : S₁ ∪ S₂ ∉ H₂ := by
  intro hm
  have := h₂.subset_top _ hm
  obtain ⟨y, hy⟩ := h₁.S_nonempty
  exact disjoint_left.1 hd hy (this (mem_union_left _ hy))

/-- The new root of a join of trees on `X` and `Y` is a minimal `C`-mixed node. -/
def _root_.CwApprox.topInd (C X Y : Finset V) : ℕ :=
  if Mixed C (X ∪ Y) ∧ ¬ Mixed C X ∧ ¬ Mixed C Y then 1 else 0

/-- The number of minimal `C`-mixed nodes of a join. -/
lemma hcount_join {S₁ S₂ : Finset V} {H₁ H₂ : Finset (Finset V)} (h₁ : IsHier S₁ H₁)
    (h₂ : IsHier S₂ H₂) (hd : Disjoint S₁ S₂) (C : Finset V) :
    hcount (join H₁ H₂ S₁ S₂) C = hcount H₁ C + hcount H₂ C + topInd C S₁ S₂ := by
  classical
  set J := join H₁ H₂ S₁ S₂ with hJ
  have hJh := join_spec h₁ h₂ hd
  -- members of H₁: subclusters in J are those of H₁
  have sub1 : ∀ L ∈ H₁, ∀ M ∈ J, M ⊂ L → M ∈ H₁ := by
    intro L hL M hM hML
    rcases mem_join.1 hM with rfl | hM | hM
    · exact absurd ((h₁.subset_top L hL).trans subset_union_left)
        (fun hh => hML.2 hh)
    · exact hM
    · exfalso
      obtain ⟨y, hy⟩ := h₂.nonempty M hM
      exact disjoint_left.1 hd (h₁.subset_top L hL (hML.1 hy)) (h₂.subset_top M hM hy)
  have sub2 : ∀ L ∈ H₂, ∀ M ∈ J, M ⊂ L → M ∈ H₂ := by
    intro L hL M hM hML
    rcases mem_join.1 hM with rfl | hM | hM
    · exact absurd ((h₂.subset_top L hL).trans subset_union_right)
        (fun hh => hML.2 hh)
    · exfalso
      obtain ⟨y, hy⟩ := h₁.nonempty M hM
      exact disjoint_left.1 hd (h₁.subset_top M hM hy) (h₂.subset_top L hL (hML.1 hy))
    · exact hM
  have e1 : (minMixed J C).filter (· ∈ H₁) = minMixed H₁ C := by
    ext L
    simp only [mem_filter, mem_minMixed]
    constructor
    · rintro ⟨⟨-, hm, hmin⟩, hL⟩
      exact ⟨hL, hm, fun M hM hML => hmin M (mem_join.2 (Or.inr (Or.inl hM))) hML⟩
    · rintro ⟨hL, hm, hmin⟩
      exact ⟨⟨mem_join.2 (Or.inr (Or.inl hL)), hm, fun M hM hML => hmin M (sub1 L hL M hM hML) hML⟩,
        hL⟩
  have e2 : (minMixed J C).filter (· ∈ H₂) = minMixed H₂ C := by
    ext L
    simp only [mem_filter, mem_minMixed]
    constructor
    · rintro ⟨⟨-, hm, hmin⟩, hL⟩
      exact ⟨hL, hm, fun M hM hML => hmin M (mem_join.2 (Or.inr (Or.inr hM))) hML⟩
    · rintro ⟨hL, hm, hmin⟩
      exact ⟨⟨mem_join.2 (Or.inr (Or.inr hL)), hm, fun M hM hML => hmin M (sub2 L hL M hM hML) hML⟩,
        hL⟩
  have e3 : (minMixed J C).filter (· = S₁ ∪ S₂) =
      if Mixed C (S₁ ∪ S₂) ∧ ¬ Mixed C S₁ ∧ ¬ Mixed C S₂ then {S₁ ∪ S₂} else ∅ := by
    ext L
    simp only [mem_filter, mem_minMixed]
    constructor
    · rintro ⟨⟨-, hm, hmin⟩, rfl⟩
      have h1 : ¬ Mixed C S₁ := hmin S₁ (mem_join.2 (Or.inr (Or.inl h₁.top_mem)))
        (ssubset_union_left_of h₂.S_nonempty hd)
      have h2 : ¬ Mixed C S₂ := hmin S₂ (mem_join.2 (Or.inr (Or.inr h₂.top_mem)))
        (ssubset_union_right_of h₁.S_nonempty hd)
      simp [hm, h1, h2]
    · intro hL
      split_ifs at hL with hc
      · rw [mem_singleton] at hL
        subst hL
        refine ⟨⟨hJh.top_mem, hc.1, ?_⟩, rfl⟩
        intro M hM hMs hmM
        rcases mem_join.1 hM with rfl | hM | hM
        · exact (lt_irrefl _ hMs)
        · exact hc.2.1 (hmM.mono (h₁.subset_top M hM))
        · exact hc.2.2 (hmM.mono (h₂.subset_top M hM))
      · simp at hL
  -- partition minMixed J C into three parts
  have hsplit : minMixed J C = (minMixed J C).filter (· = S₁ ∪ S₂) ∪
      ((minMixed J C).filter (· ∈ H₁) ∪ (minMixed J C).filter (· ∈ H₂)) := by
    ext L
    simp only [mem_union, mem_filter]
    constructor
    · intro hL
      have hLJ := (mem_minMixed.1 hL).1
      rcases mem_join.1 hLJ with h | h | h
      · exact Or.inl ⟨hL, h⟩
      · exact Or.inr (Or.inl ⟨hL, h⟩)
      · exact Or.inr (Or.inr ⟨hL, h⟩)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hdisj12 : Disjoint ((minMixed J C).filter (· ∈ H₁)) ((minMixed J C).filter (· ∈ H₂)) := by
    rw [disjoint_left]
    intro L h1 h2
    have hL1 := (mem_filter.1 h1).2
    have hL2 := (mem_filter.1 h2).2
    obtain ⟨y, hy⟩ := h₁.nonempty L hL1
    exact disjoint_left.1 hd (h₁.subset_top L hL1 hy) (h₂.subset_top L hL2 hy)
  have hdisj3 : Disjoint ((minMixed J C).filter (· = S₁ ∪ S₂))
      ((minMixed J C).filter (· ∈ H₁) ∪ (minMixed J C).filter (· ∈ H₂)) := by
    rw [disjoint_left]
    intro L h3 h12
    have hL := (mem_filter.1 h3).2
    subst hL
    rcases mem_union.1 h12 with h | h
    · exact top_not_mem_left h₁ h₂ hd (mem_filter.1 h).2
    · exact top_not_mem_right h₁ h₂ hd (mem_filter.1 h).2
  unfold hcount
  rw [hsplit, card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj12, e1, e2, e3]
  unfold topInd
  split_ifs <;> simp [add_comm]

/-! ### Restriction to a set of leaves -/

/-- The clusters of the restriction of a tree to the leaf set `W`: the nonempty traces `L ∩ W`. -/
def restr (H : Finset (Finset V)) (W : Finset V) : Finset (Finset V) :=
  (H.image (· ∩ W)).filter (·.Nonempty)

omit [Fintype V] in
lemma mem_restr {H : Finset (Finset V)} {W L' : Finset V} :
    L' ∈ restr H W ↔ (∃ L ∈ H, L ∩ W = L') ∧ L'.Nonempty := by
  simp [restr]

lemma restrict (h : IsHier S H) {W : Finset V} (hW : W ⊆ S) (hne : W.Nonempty) :
    IsHier W (restr H W) where
  top_mem := mem_restr.2 ⟨⟨S, h.top_mem, inter_eq_right.2 hW⟩, hne⟩
  subset_top L hL := by
    obtain ⟨⟨M, -, rfl⟩, -⟩ := mem_restr.1 hL
    exact inter_subset_right
  singleton_mem v hv := mem_restr.2 ⟨⟨{v}, h.singleton_mem v (hW hv),
    by rw [inter_eq_left]; exact singleton_subset_iff.2 hv⟩, singleton_nonempty v⟩
  nonempty L hL := (mem_restr.1 hL).2
  laminar L hL M hM := by
    obtain ⟨⟨L₀, hL₀, rfl⟩, -⟩ := mem_restr.1 hL
    obtain ⟨⟨M₀, hM₀, rfl⟩, -⟩ := mem_restr.1 hM
    rcases h.laminar L₀ hL₀ M₀ hM₀ with h1 | h1 | h1
    · exact Or.inl (inter_subset_inter_right h1)
    · exact Or.inr (Or.inl (inter_subset_inter_right h1))
    · exact Or.inr (Or.inr (disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left h1)))
  binary L' hL' hc := by
    obtain ⟨⟨L₀, hL₀, hL₀W⟩, hne'⟩ := mem_restr.1 hL'
    -- choose a minimal `L` with `L ∩ W = L'`
    have hex : (H.filter fun L => L ∩ W = L').Nonempty := ⟨L₀, mem_filter.2 ⟨hL₀, hL₀W⟩⟩
    obtain ⟨L, hLf, hLmin⟩ := exists_min_image _ card hex
    obtain ⟨hL, hLW⟩ := mem_filter.1 hLf
    have hcL : 1 < L.card := by
      calc 1 < L'.card := hc
        _ ≤ L.card := card_le_card (hLW ▸ inter_subset_left)
    obtain ⟨L₁, h1, L₂, h2, hd, hu⟩ := h.binary L hL hcL
    have hsplit : (L₁ ∩ W) ∪ (L₂ ∩ W) = L' := by rw [← union_inter_distrib_right, hu, hLW]
    have hne1 : (L₁ ∩ W).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have : L₂ ∩ W = L' := by rw [← hsplit, hn, empty_union]
      have hlt : L₂.card < L.card := card_lt_card (hu ▸ h.ssubset_of_child_right h1 hd)
      exact absurd (hLmin L₂ (mem_filter.2 ⟨h2, this⟩)) (not_le.2 hlt)
    have hne2 : (L₂ ∩ W).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have : L₁ ∩ W = L' := by rw [← hsplit, hn, union_empty]
      have hlt : L₁.card < L.card := card_lt_card (hu ▸ h.ssubset_of_child_left h2 hd)
      exact absurd (hLmin L₁ (mem_filter.2 ⟨h1, this⟩)) (not_le.2 hlt)
    exact ⟨L₁ ∩ W, mem_restr.2 ⟨⟨L₁, h1, rfl⟩, hne1⟩, L₂ ∩ W, mem_restr.2 ⟨⟨L₂, h2, rfl⟩, hne2⟩,
      disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hd),
      hsplit⟩

/-- Every mixed member of a hierarchy contains a minimal mixed member. -/
lemma exists_minMixed_subset {C L : Finset V} (hL : L ∈ H) (hm : Mixed C L) :
    ∃ N ∈ minMixed H C, N ⊆ L := by
  have hex : (H.filter fun M => M ⊆ L ∧ Mixed C M).Nonempty :=
    ⟨L, mem_filter.2 ⟨hL, subset_rfl, hm⟩⟩
  obtain ⟨N, hNf, hNmin⟩ := exists_min_image _ card hex
  obtain ⟨hN, hNL, hNm⟩ := mem_filter.1 hNf
  refine ⟨N, mem_minMixed.2 ⟨hN, hNm, fun M hM hMN hMm => ?_⟩, hNL⟩
  have := hNmin M (mem_filter.2 ⟨hM, hMN.1.trans hNL, hMm⟩)
  exact absurd (card_lt_card hMN) (not_lt.2 this)

/-- Restriction does not increase the number of minimal mixed nodes. -/
lemma hcount_restr_le (h : IsHier S H) (W C : Finset V) :
    hcount (restr H W) C ≤ hcount H C := by
  classical
  unfold hcount
  -- relate a minimal mixed trace `L'` to minimal mixed members of `H` inside a minimal
  -- preimage of `L'`.
  refine card_le_card_of_forall_subsingleton
    (fun L' N => ∀ L ∈ H, L ∩ W = L' → (∀ M ∈ H, M ∩ W = L' → L.card ≤ M.card) → N ⊆ L)
    ?_ ?_
  · intro L' hL'
    obtain ⟨hL'r, hm', -⟩ := mem_minMixed.1 hL'
    obtain ⟨⟨L₀, hL₀, hL₀W⟩, -⟩ := mem_restr.1 hL'r
    have hex : (H.filter fun L => L ∩ W = L').Nonempty := ⟨L₀, mem_filter.2 ⟨hL₀, hL₀W⟩⟩
    obtain ⟨L, hLf, hLmin⟩ := exists_min_image _ card hex
    obtain ⟨hL, hLW⟩ := mem_filter.1 hLf
    have hmL : Mixed C L := hm'.mono (hLW ▸ inter_subset_left)
    obtain ⟨N, hN, hNL⟩ := exists_minMixed_subset hL hmL
    refine ⟨N, hN, fun L₁ hL₁ hL₁W hL₁min => ?_⟩
    -- `L₁` and `L` are both minimal preimages of `L'`; they have the same cardinality and
    -- intersect, hence coincide.
    have hc1 := hL₁min L hL hLW
    have hc2 := hLmin L₁ (mem_filter.2 ⟨hL₁, hL₁W⟩)
    obtain ⟨x, hx⟩ := hm'.1
    have hxL : x ∈ L := (hLW ▸ (mem_inter.1 hx).1 : x ∈ L ∩ W) |> fun h => (mem_inter.1 h).1
    have hxL₁ : x ∈ L₁ := (hL₁W ▸ (mem_inter.1 hx).1 : x ∈ L₁ ∩ W) |> fun h => (mem_inter.1 h).1
    rcases h.nested_of_mem hL hL₁ hxL hxL₁ with hs | hs
    · have : L = L₁ := eq_of_subset_of_card_le hs hc1
      exact this ▸ hNL
    · have : L₁ = L := eq_of_subset_of_card_le hs hc2
      exact this ▸ hNL
  · intro N hN L'₁ hL'₁ L'₂ hL'₂
    simp only [Set.mem_ofPred_eq] at hL'₁ hL'₂
    obtain ⟨hm1, hr1⟩ := hL'₁
    obtain ⟨hm2, hr2⟩ := hL'₂
    obtain ⟨hL'₁r, hmix1, hmin1⟩ := mem_minMixed.1 hm1
    obtain ⟨hL'₂r, hmix2, hmin2⟩ := mem_minMixed.1 hm2
    obtain ⟨⟨A₀, hA₀, hA₀W⟩, -⟩ := mem_restr.1 hL'₁r
    obtain ⟨⟨B₀, hB₀, hB₀W⟩, -⟩ := mem_restr.1 hL'₂r
    have hex1 : (H.filter fun L => L ∩ W = L'₁).Nonempty := ⟨A₀, mem_filter.2 ⟨hA₀, hA₀W⟩⟩
    have hex2 : (H.filter fun L => L ∩ W = L'₂).Nonempty := ⟨B₀, mem_filter.2 ⟨hB₀, hB₀W⟩⟩
    obtain ⟨L₁, hL₁f, hL₁min⟩ := exists_min_image _ card hex1
    obtain ⟨L₂, hL₂f, hL₂min⟩ := exists_min_image _ card hex2
    obtain ⟨hL₁, hL₁W⟩ := mem_filter.1 hL₁f
    obtain ⟨hL₂, hL₂W⟩ := mem_filter.1 hL₂f
    have hN1 : N ⊆ L₁ := hr1 L₁ hL₁ hL₁W (fun M hM hMW => hL₁min M (mem_filter.2 ⟨hM, hMW⟩))
    have hN2 : N ⊆ L₂ := hr2 L₂ hL₂ hL₂W (fun M hM hMW => hL₂min M (mem_filter.2 ⟨hM, hMW⟩))
    obtain ⟨y, hy⟩ := h.nonempty N (mem_minMixed.1 hN).1
    rcases h.nested_of_mem hL₁ hL₂ (hN1 hy) (hN2 hy) with hs | hs
    · have hsub : L'₁ ⊆ L'₂ := hL₁W ▸ hL₂W ▸ inter_subset_inter_right hs
      by_contra hne
      exact hmin2 L'₁ hL'₁r (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) hmix1
    · have hsub : L'₂ ⊆ L'₁ := hL₁W ▸ hL₂W ▸ inter_subset_inter_right hs
      by_contra hne
      exact hmin1 L'₂ hL'₂r (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne⟩) hmix2

/-! ### Substituting a subtree -/

/-- Replace the subtree of `H` rooted at `L` by a tree `H'` with leaf set `L`. -/
def subst (H : Finset (Finset V)) (L : Finset V) (H' : Finset (Finset V)) : Finset (Finset V) :=
  H.filter (fun M => ¬ M ⊆ L) ∪ H'

omit [Fintype V] in
lemma mem_subst {H H' : Finset (Finset V)} {L M : Finset V} :
    M ∈ subst H L H' ↔ (M ∈ H ∧ ¬ M ⊆ L) ∨ M ∈ H' := by
  simp [subst]

omit [Fintype V] in
lemma subst_child (h : IsHier S H) {L M M₁ M₂ : Finset V} (hL : L ∈ H) (hM : M ∈ H)
    (hML : ¬ M ⊆ L) (h1 : M₁ ∈ H) (h2 : M₂ ∈ H) (hd : Disjoint M₁ M₂) (hu : M₁ ∪ M₂ = M)
    (h1L : M₁ ⊆ L) : M₁ = L := by
  rcases h.laminar M hM L hL with h3 | h3 | h3
  · exact absurd h3 hML
  · have hLM : L ⊂ M := Finset.ssubset_iff_subset_ne.2 ⟨h3, fun he => hML (by rw [← he])⟩
    rcases h.subset_child h1 h2 hu hL hLM with h4 | h4
    · exact subset_antisymm h1L h4
    · exfalso
      obtain ⟨y, hy⟩ := h.nonempty M₁ h1
      exact disjoint_left.1 hd hy (h4 (h1L hy))
  · exfalso
    obtain ⟨y, hy⟩ := h.nonempty M₁ h1
    have hyM : y ∈ M := hu ▸ mem_union_left _ hy
    exact disjoint_left.1 h3 hyM (h1L hy)

omit [Fintype V] in
lemma subst_spec (h : IsHier S H) {L : Finset V} (hL : L ∈ H) {H' : Finset (Finset V)}
    (h' : IsHier L H') : IsHier S (subst H L H') where
  top_mem := by
    by_cases hS : S ⊆ L
    · have : L = S := subset_antisymm (h.subset_top L hL) hS
      exact mem_subst.2 (Or.inr (this ▸ h'.top_mem))
    · exact mem_subst.2 (Or.inl ⟨h.top_mem, hS⟩)
  subset_top M hM := by
    rcases mem_subst.1 hM with ⟨hM, -⟩ | hM
    · exact h.subset_top M hM
    · exact (h'.subset_top M hM).trans (h.subset_top L hL)
  singleton_mem v hv := by
    by_cases hvL : v ∈ L
    · exact mem_subst.2 (Or.inr (h'.singleton_mem v hvL))
    · exact mem_subst.2 (Or.inl ⟨h.singleton_mem v hv, fun hh => hvL (singleton_subset_iff.1 hh)⟩)
  nonempty M hM := by
    rcases mem_subst.1 hM with ⟨hM, -⟩ | hM
    · exact h.nonempty M hM
    · exact h'.nonempty M hM
  laminar M hM N hN := by
    have key : ∀ M ∈ H, ¬ M ⊆ L → ∀ N ∈ H', N ⊆ M ∨ Disjoint N M := by
      intro M hM hML N hN
      rcases h.laminar M hM L hL with h1 | h1 | h1
      · exact absurd h1 hML
      · exact Or.inl ((h'.subset_top N hN).trans h1)
      · exact Or.inr (disjoint_of_subset_left (h'.subset_top N hN) h1.symm)
    rcases mem_subst.1 hM with ⟨hM, hML⟩ | hM <;> rcases mem_subst.1 hN with ⟨hN, hNL⟩ | hN
    · exact h.laminar M hM N hN
    · rcases key M hM hML N hN with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1.symm)
    · rcases key N hN hNL M hM with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · exact h'.laminar M hM N hN
  binary M hM hc := by
    rcases mem_subst.1 hM with ⟨hM, hML⟩ | hM'
    · obtain ⟨M₁, h1, M₂, h2, hd, hu⟩ := h.binary M hM hc
      have hu' : M₂ ∪ M₁ = M := by rw [union_comm]; exact hu
      refine ⟨M₁, ?_, M₂, ?_, hd, hu⟩
      · by_cases h1L : M₁ ⊆ L
        · rw [subst_child h hL hM hML h1 h2 hd hu h1L]
          exact mem_subst.2 (Or.inr h'.top_mem)
        · exact mem_subst.2 (Or.inl ⟨h1, h1L⟩)
      · by_cases h2L : M₂ ⊆ L
        · rw [subst_child h hL hM hML h2 h1 hd.symm hu' h2L]
          exact mem_subst.2 (Or.inr h'.top_mem)
        · exact mem_subst.2 (Or.inl ⟨h2, h2L⟩)
    · obtain ⟨M₁, h1, M₂, h2, hd, hu⟩ := h'.binary M hM' hc
      exact ⟨M₁, mem_subst.2 (Or.inr h1), M₂, mem_subst.2 (Or.inr h2), hd, hu⟩

omit [Fintype V] in
/-- For a member `M` of `H` not inside `L ∈ H`, a member of `H` inside `L` and strictly inside
`M` forces `L ⊂ M`. -/
lemma ssubset_of_inside (h : IsHier S H) {L M N : Finset V} (hL : L ∈ H) (hM : M ∈ H)
    (hML : ¬ M ⊆ L) (hNne : N.Nonempty) (hNL : N ⊆ L) (hNM : N ⊆ M) : L ⊂ M := by
  obtain ⟨y, hy⟩ := hNne
  rcases h.nested_of_mem hL hM (hNL hy) (hNM hy) with h1 | h1
  · exact Finset.ssubset_iff_subset_ne.2 ⟨h1, fun he => hML (by rw [← he])⟩
  · exact absurd h1 hML

/-- Local replacement: substituting a subtree changes the number of minimal mixed nodes by the
difference between the new and the old subtree. -/
lemma hcount_subst (h : IsHier S H) {L : Finset V} (hL : L ∈ H) {H' : Finset (Finset V)}
    (h' : IsHier L H') (C : Finset V) :
    hcount (subst H L H') C + hcount (H.filter (· ⊆ L)) C = hcount H C + hcount H' C := by
  classical
  have E1 : (minMixed (subst H L H') C).filter (fun M => ¬ M ⊆ L) =
      (minMixed H C).filter (fun M => ¬ M ⊆ L) := by
    ext M
    simp only [mem_filter, mem_minMixed, mem_subst]
    constructor
    · rintro ⟨⟨hMs, hm, hmin⟩, hML⟩
      have hMH : M ∈ H := by
        rcases hMs with ⟨hMH, -⟩ | hMH'
        · exact hMH
        · exact absurd (h'.subset_top M hMH') hML
      refine ⟨⟨hMH, hm, fun N hN hNM hNm => ?_⟩, hML⟩
      by_cases hNL : N ⊆ L
      · have hLM := h.ssubset_of_inside hL hMH hML (h.nonempty N hN) hNL hNM.1
        exact hmin L (Or.inr h'.top_mem) hLM (hNm.mono hNL)
      · exact hmin N (Or.inl ⟨hN, hNL⟩) hNM hNm
    · rintro ⟨⟨hMH, hm, hmin⟩, hML⟩
      refine ⟨⟨Or.inl ⟨hMH, hML⟩, hm, fun N hN hNM hNm => ?_⟩, hML⟩
      rcases hN with ⟨hN, -⟩ | hN'
      · exact hmin N hN hNM hNm
      · have hNL := h'.subset_top N hN'
        have hLM := h.ssubset_of_inside hL hMH hML (h'.nonempty N hN') hNL hNM.1
        exact hmin L hL hLM (hNm.mono hNL)
  have E2 : (minMixed (subst H L H') C).filter (fun M => M ⊆ L) = minMixed H' C := by
    ext M
    simp only [mem_filter, mem_minMixed, mem_subst]
    constructor
    · rintro ⟨⟨hMs, hm, hmin⟩, hML⟩
      have hMH' : M ∈ H' := by
        rcases hMs with ⟨-, hML'⟩ | hMH'
        · exact absurd hML hML'
        · exact hMH'
      exact ⟨hMH', hm, fun N hN hNM => hmin N (Or.inr hN) hNM⟩
    · rintro ⟨hMH', hm, hmin⟩
      have hML := h'.subset_top M hMH'
      refine ⟨⟨Or.inr hMH', hm, fun N hN hNM => ?_⟩, hML⟩
      rcases hN with ⟨-, hNL⟩ | hN'
      · exact absurd (hNM.1.trans hML) hNL
      · exact hmin N hN' hNM
  have E3 : (minMixed H C).filter (fun M => M ⊆ L) = minMixed (H.filter (· ⊆ L)) C := by
    ext M
    simp only [mem_filter, mem_minMixed]
    constructor
    · rintro ⟨⟨hMH, hm, hmin⟩, hML⟩
      exact ⟨⟨hMH, hML⟩, hm, fun N hN hNM => hmin N hN.1 hNM⟩
    · rintro ⟨⟨hMH, hML⟩, hm, hmin⟩
      exact ⟨⟨hMH, hm, fun N hN hNM => hmin N ⟨hN, hNM.1.trans hML⟩ hNM⟩, hML⟩
  have c1 := card_filter_add_card_filter_not (s := minMixed (subst H L H') C) (fun M => M ⊆ L)
  have c2 := card_filter_add_card_filter_not (s := minMixed H C) (fun M => M ⊆ L)
  unfold hcount
  rw [E2, E1] at c1
  rw [E3] at c2
  omega

/-! ### Existence -/

omit [Fintype V] in
lemma exists_isHier {S : Finset V} (hS : S.Nonempty) : ∃ H, IsHier S H := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨{{a}}, ?_⟩
    exact {
      top_mem := mem_singleton_self _
      subset_top := fun L hL => by rw [mem_singleton.1 hL]
      singleton_mem := fun v hv => by rw [mem_singleton.1 hv]; exact mem_singleton_self _
      nonempty := fun L hL => by rw [mem_singleton.1 hL]; exact singleton_nonempty a
      laminar := fun L hL M hM => by
        rw [mem_singleton.1 hL, mem_singleton.1 hM]; exact Or.inl subset_rfl
      binary := fun L hL hc => by
        rw [mem_singleton.1 hL, card_singleton] at hc; exact absurd hc (lt_irrefl 1) }
  | cons a s ha hs ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H₁, hH₁⟩ : ∃ H₁, IsHier {a} H₁ := ⟨{{a}}, {
      top_mem := mem_singleton_self _
      subset_top := fun L hL => by rw [mem_singleton.1 hL]
      singleton_mem := fun v hv => by rw [mem_singleton.1 hv]; exact mem_singleton_self _
      nonempty := fun L hL => by rw [mem_singleton.1 hL]; exact singleton_nonempty a
      laminar := fun L hL M hM => by
        rw [mem_singleton.1 hL, mem_singleton.1 hM]; exact Or.inl subset_rfl
      binary := fun L hL hc => by
        rw [mem_singleton.1 hL, card_singleton] at hc; exact absurd hc (lt_irrefl 1) }⟩
    have hd : Disjoint {a} s := disjoint_singleton_left.2 ha
    have := join_spec hH₁ hH hd
    rw [cons_eq_insert, insert_eq]
    exact ⟨_, this⟩

/-! ### Tree induction -/

/-- Induction over the nodes of a hierarchy, from the leaves upwards. -/
theorem induction_on (h : IsHier S H) {P : Finset V → Prop}
    (leaf : ∀ v ∈ S, P {v})
    (node : ∀ L ∈ H, ∀ L₁ ∈ H, ∀ L₂ ∈ H, Disjoint L₁ L₂ → L₁ ∪ L₂ = L → P L₁ → P L₂ → P L) :
    ∀ L ∈ H, P L := by
  suffices key : ∀ n, ∀ L ∈ H, L.card = n → P L from fun L hL => key _ L hL rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih L hL hn
  by_cases h1 : L.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    exact leaf v (h.subset_top _ hL (mem_singleton_self v))
  · have hc : 1 < L.card := by
      have := h.card_pos hL
      omega
    obtain ⟨L₁, h1', L₂, h2', hd, hu⟩ := h.binary L hL hc
    have c1 : L₁.card < n := hn ▸ card_lt_card (hu ▸ h.ssubset_of_child_left h2' hd)
    have c2 : L₂.card < n := hn ▸ card_lt_card (hu ▸ h.ssubset_of_child_right h1' hd)
    exact node L hL L₁ h1' L₂ h2' hd hu (ih _ c1 L₁ h1' rfl) (ih _ c2 L₂ h2' rfl)

/-! ### Parents -/

/-- The parent of a cluster `c`: the intersection of the members strictly containing `c`. -/
def par (H : Finset (Finset V)) (c : Finset V) : Finset V :=
  (H.filter (c ⊂ ·)).inf id

lemma par_eq_of (_h : IsHier S H) {c p : Finset V} (hp : p ∈ H) (hcp : c ⊂ p)
    (hmin : ∀ M ∈ H, c ⊂ M → p ⊆ M) : par H c = p := by
  apply le_antisymm
  · exact Finset.inf_le (f := id) (mem_filter.2 ⟨hp, hcp⟩)
  · exact Finset.le_inf fun M hM => hmin M (mem_filter.1 hM).1 (mem_filter.1 hM).2

/-- The parent of a child is the node itself. -/
lemma par_child (h : IsHier S H) {L L₁ L₂ : Finset V} (hL : L ∈ H) (hL₁ : L₁ ∈ H) (hL₂ : L₂ ∈ H)
    (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) : par H L₁ = L := by
  apply h.par_eq_of hL (hu ▸ h.ssubset_of_child_left hL₂ hd)
  intro M hM hLM
  obtain ⟨y, hy⟩ := h.nonempty L₁ hL₁
  have hyL : y ∈ L := hu ▸ mem_union_left _ hy
  rcases h.nested_of_mem hL hM hyL (hLM.1 hy) with h1 | h1
  · exact h1
  · by_cases he : M = L
    · rw [he]
    · have hML : M ⊂ L := Finset.ssubset_iff_subset_ne.2 ⟨h1, he⟩
      rcases h.subset_child hL₁ hL₂ hu hM hML with h2 | h2
      · exact absurd (subset_antisymm h2 hLM.1) (fun e => hLM.2 (e ▸ subset_rfl))
      · exfalso
        exact disjoint_left.1 hd hy (h2 (hLM.1 hy))

lemma par_child_right (h : IsHier S H) {L L₁ L₂ : Finset V} (hL : L ∈ H) (hL₁ : L₁ ∈ H)
    (hL₂ : L₂ ∈ H) (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) : par H L₂ = L :=
  h.par_child hL hL₂ hL₁ hd.symm (by rw [union_comm]; exact hu)

/-- Every non-top cluster is a child of its parent; its sibling is `par H c \ c`. -/
lemma par_spec (h : IsHier S H) {c : Finset V} (hc : c ∈ H) (hcS : c ≠ S) :
    par H c ∈ H ∧ par H c \ c ∈ H ∧ Disjoint c (par H c \ c) ∧ c ∪ (par H c \ c) = par H c := by
  have hT : (H.filter (c ⊂ ·)).Nonempty :=
    ⟨S, mem_filter.2 ⟨h.top_mem, Finset.ssubset_iff_subset_ne.2 ⟨h.subset_top c hc, hcS⟩⟩⟩
  obtain ⟨p, hpT, hpmin⟩ := exists_min_image _ card hT
  obtain ⟨hp, hcp⟩ := mem_filter.1 hpT
  have hmin : ∀ M ∈ H, c ⊂ M → p ⊆ M := by
    intro M hM hcM
    obtain ⟨y, hy⟩ := h.nonempty c hc
    rcases h.nested_of_mem hp hM (hcp.1 hy) (hcM.1 hy) with h1 | h1
    · exact h1
    · by_contra hne
      have hlt : M ⊂ p := Finset.ssubset_iff_subset_ne.2 ⟨h1, fun e => hne (e ▸ subset_rfl)⟩
      exact absurd (hpmin M (mem_filter.2 ⟨hM, hcM⟩)) (not_le.2 (card_lt_card hlt))
  have hpar : par H c = p := h.par_eq_of hp hcp hmin
  rw [hpar]
  have hcard : 1 < p.card := by
    have := card_lt_card hcp
    have := h.card_pos hc
    omega
  obtain ⟨P₁, h1, P₂, h2, hd, hu⟩ := h.binary p hp hcard
  rcases h.subset_child h1 h2 hu hc hcp with hc1 | hc2
  · have he : c = P₁ := by
      by_contra hne
      have hlt : c ⊂ P₁ := Finset.ssubset_iff_subset_ne.2 ⟨hc1, hne⟩
      have := hmin P₁ h1 hlt
      exact (hu ▸ h.ssubset_of_child_left h2 hd).2 this
    subst he
    have : p \ c = P₂ := by
      rw [← hu, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]; exact hd.symm
    rw [this]
    exact ⟨hp, h2, hd, hu⟩
  · have he : c = P₂ := by
      by_contra hne
      have hlt : c ⊂ P₂ := Finset.ssubset_iff_subset_ne.2 ⟨hc2, hne⟩
      have := hmin P₂ h2 hlt
      exact (hu ▸ h.ssubset_of_child_right h1 hd).2 this
    subst he
    have : p \ c = P₁ := by
      rw [← hu, union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint]; exact hd
    rw [this]
    refine ⟨hp, h1, hd.symm, ?_⟩
    rw [union_comm]; exact hu

lemma ssubset_par (h : IsHier S H) {c : Finset V} (hc : c ∈ H) (hcS : c ≠ S) : c ⊂ par H c := by
  obtain ⟨-, hsib, hd, hu⟩ := h.par_spec hc hcS
  rw [← hu]
  exact h.ssubset_of_child_left hsib hd

/-- Splitting a sum over the clusters strictly inside `L = L₁ ⊔ L₂`. -/
lemma sum_ssubset_split (h : IsHier S H) {E : Finset (Finset V)} (hE : E ⊆ H)
    (w : Finset V → ℕ) {L L₁ L₂ : Finset V} (hL₁ : L₁ ∈ H) (hL₂ : L₂ ∈ H) (hd : Disjoint L₁ L₂)
    (hu : L₁ ∪ L₂ = L) :
    ∑ c ∈ E.filter (· ⊂ L), w c = ∑ c ∈ E.filter (· ⊂ L₁), w c + ∑ c ∈ E.filter (· ⊂ L₂), w c +
      (if L₁ ∈ E then w L₁ else 0) + (if L₂ ∈ E then w L₂ else 0) := by
  have hsplit : E.filter (· ⊂ L) =
      (E.filter (· ⊂ L₁) ∪ E.filter (· = L₁)) ∪ (E.filter (· ⊂ L₂) ∪ E.filter (· = L₂)) := by
    ext c
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hcE, hcL⟩
      rcases h.subset_child hL₁ hL₂ hu (hE hcE) hcL with h1 | h1
      · by_cases he : c = L₁
        · exact Or.inl (Or.inr ⟨hcE, he⟩)
        · exact Or.inl (Or.inl ⟨hcE, Finset.ssubset_iff_subset_ne.2 ⟨h1, he⟩⟩)
      · by_cases he : c = L₂
        · exact Or.inr (Or.inr ⟨hcE, he⟩)
        · exact Or.inr (Or.inl ⟨hcE, Finset.ssubset_iff_subset_ne.2 ⟨h1, he⟩⟩)
    · have s1 : L₁ ⊂ L := hu ▸ h.ssubset_of_child_left hL₂ hd
      have s2 : L₂ ⊂ L := hu ▸ h.ssubset_of_child_right hL₁ hd
      rintro ((⟨hcE, hc⟩ | ⟨hcE, rfl⟩) | (⟨hcE, hc⟩ | ⟨hcE, rfl⟩))
      · exact ⟨hcE, hc.trans s1⟩
      · exact ⟨hcE, s1⟩
      · exact ⟨hcE, hc.trans s2⟩
      · exact ⟨hcE, s2⟩
  have d1 : ∀ L' ∈ H, Disjoint (E.filter (· ⊂ L')) (E.filter (· = L')) := by
    intro L' _
    rw [disjoint_left]
    intro c h1 h2
    have := (mem_filter.1 h1).2
    rw [(mem_filter.1 h2).2] at this
    exact lt_irrefl _ this
  have d12 : Disjoint (E.filter (· ⊂ L₁) ∪ E.filter (· = L₁))
      (E.filter (· ⊂ L₂) ∪ E.filter (· = L₂)) := by
    rw [disjoint_left]
    intro c h1 h2
    have hc1 : c ⊆ L₁ := by
      rcases mem_union.1 h1 with h | h
      · exact (mem_filter.1 h).2.1
      · rw [(mem_filter.1 h).2]
    have hc2 : c ⊆ L₂ := by
      rcases mem_union.1 h2 with h | h
      · exact (mem_filter.1 h).2.1
      · rw [(mem_filter.1 h).2]
    have hcE : c ∈ E := by
      rcases mem_union.1 h1 with h | h
      · exact (mem_filter.1 h).1
      · exact (mem_filter.1 h).1
    obtain ⟨y, hy⟩ := h.nonempty c (hE hcE)
    exact disjoint_left.1 hd (hc1 hy) (hc2 hy)
  have eq1 : ∀ L', ∑ c ∈ E.filter (· = L'), w c = if L' ∈ E then w L' else 0 := by
    intro L'
    rw [Finset.filter_eq' E L']
    split_ifs <;> simp
  rw [hsplit, sum_union d12, sum_union (d1 L₁ hL₁), sum_union (d1 L₂ hL₂), eq1, eq1]
  ring

/-! ### The subtree at a node as a join -/

omit [Fintype V] in
lemma filter_subset_eq_join (h : IsHier S H) {L L₁ L₂ : Finset V} (hL : L ∈ H) (hL₁ : L₁ ∈ H)
    (hL₂ : L₂ ∈ H) (_hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) :
    H.filter (· ⊆ L) = join (H.filter (· ⊆ L₁)) (H.filter (· ⊆ L₂)) L₁ L₂ := by
  ext M
  simp only [mem_filter, mem_join]
  constructor
  · rintro ⟨hM, hML⟩
    by_cases he : M = L
    · left; rw [he, hu]
    · rcases h.subset_child hL₁ hL₂ hu hM (Finset.ssubset_iff_subset_ne.2 ⟨hML, he⟩) with h1 | h1
      · exact Or.inr (Or.inl ⟨hM, h1⟩)
      · exact Or.inr (Or.inr ⟨hM, h1⟩)
  · rintro (rfl | ⟨hM, h1⟩ | ⟨hM, h1⟩)
    · rw [hu]; exact ⟨hL, subset_rfl⟩
    · exact ⟨hM, h1.trans (by rw [← hu]; exact subset_union_left)⟩
    · exact ⟨hM, h1.trans (by rw [← hu]; exact subset_union_right)⟩

omit [Fintype V] in
lemma sum_filter_subset_node (h : IsHier S H) (w : Finset V → ℕ) {L L₁ L₂ : Finset V}
    (hL : L ∈ H) (hL₁ : L₁ ∈ H) (hL₂ : L₂ ∈ H) (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) :
    ∑ c ∈ H.filter (· ⊆ L), w c =
      ∑ c ∈ H.filter (· ⊆ L₁), w c + ∑ c ∈ H.filter (· ⊆ L₂), w c + w L := by
  have h1 := h.sub hL₁
  have h2 := h.sub hL₂
  rw [h.filter_subset_eq_join hL hL₁ hL₂ hd hu, join, sum_insert, sum_union, hu]
  · ring
  · rw [disjoint_left]
    intro M hM1 hM2
    obtain ⟨y, hy⟩ := h1.nonempty M hM1
    exact disjoint_left.1 hd (h1.subset_top M hM1 hy) (h2.subset_top M hM2 hy)
  · intro hmem
    rcases mem_union.1 hmem with hm | hm
    · exact top_not_mem_left h1 h2 hd hm
    · exact top_not_mem_right h1 h2 hd hm

omit [Fintype V] in
lemma sum_filter_subset_leaf (h : IsHier S H) (w : Finset V → ℕ) {v : V} (hv : v ∈ S) :
    ∑ c ∈ H.filter (· ⊆ {v}), w c = w {v} := by
  have : H.filter (· ⊆ {v}) = {{v}} := by
    ext M
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hM, hMv⟩
      exact (subset_singleton_iff.1 hMv).resolve_left (h.nonempty M hM).ne_empty
    · rintro rfl
      exact ⟨h.singleton_mem v hv, subset_rfl⟩
  rw [this, sum_singleton]

lemma one_le_hcount_sub (_h : IsHier S H) {L C : Finset V} (hL : L ∈ H) (hm : Mixed C L) :
    1 ≤ hcount (H.filter (· ⊆ L)) C := by
  obtain ⟨N, hN, -⟩ :=
    exists_minMixed_subset (H := H.filter (· ⊆ L)) (mem_filter.2 ⟨hL, subset_rfl⟩) hm
  exact Finset.card_pos.2 ⟨N, hN⟩

end IsHier

end CwApprox
