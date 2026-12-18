import CwApprox.Aggregate

/-!
# Section 4: bounding the number of minimal mixed nodes (Lemma 4.1, Corollary 4.2)

The construction of the paper rebuilds the layout `O` from the leaves upwards.  We follow it
literally, by induction over the clusters of `O`:

* a *side subtree* (a cluster disjoint from the marked leaves `Z`) that meets both sides of the
  cut is replaced by the two restrictions `F|A`, `F|B` joined under a new root;
* at a *path node* (an unmarked cluster meeting `Z`) with lower cluster `D` and side subtree `F`,
  the restrictions of `F` are attached one at a time when this keeps the width at most `k`
  (and `D` meets both sides), and otherwise as a whole;
* at a *marked* cluster the two rebuilt subtrees are joined.

The marked clusters are the root and the lowest common ancestors of nonempty sets of marked
leaves; equivalently, the root and the clusters `L` meeting `Z` that are the smallest clusters
containing `L ∩ Z`.
-/

open Finset Module

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Basis leaves and Claim 4.2 -/

/-- If the vectors `N(y) ∩ C` for `y ∈ Z_C` span the odd neighborhoods on side `C`, then two
vertices of `C` with the same neighbors in `Z_C` have the same neighbors outside `C`. -/
lemma same_nbrs_of_span {C Zc : Finset V}
    (hspan : oddSpace G C ≤ Submodule.span (ZMod 2) (nbVec G C '' ↑Zc))
    {x x' : V} (hx : x ∈ C) (hx' : x' ∈ C) (h : ∀ y ∈ Zc, G.Adj x y ↔ G.Adj x' y) :
    ∀ y, y ∉ C → (G.Adj x y ↔ G.Adj x' y) := by
  let φ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj x : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) - LinearMap.proj x'
  have key : ∀ y, φ (nbVec G C y) = 0 ↔ (G.Adj x y ↔ G.Adj x' y) := by
    intro y
    have e1 : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
    have e2 : G.Adj y x' ↔ G.Adj x' y := G.adj_comm y x'
    simp only [φ, LinearMap.sub_apply, LinearMap.proj_apply, nbVec, hx, hx', true_and, e1, e2]
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x' y <;> simp [h1, h2]
  have hle : Submodule.span (ZMod 2) (nbVec G C '' ↑Zc) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact (key y).2 (h y hy)
  intro y hy
  have hmem : nbVec G C y ∈ oddSpace G C := nbVec_mem hy
  exact (key y).1 (hle (hspan hmem))

/-- Claim 4.2, one side. -/
lemma outCompl_inter_le {C Zc W : Finset V}
    (hspan : oddSpace G C ≤ Submodule.span (ZMod 2) (nbVec G C '' ↑Zc)) (hW : Disjoint W Zc) :
    outCompl G (W ∩ C) ≤ outCompl G W := by
  unfold outCompl
  refine (card_image_le_of_factor (W ∩ C) (extNbhd G (W ∩ C)) (extNbhd G W) ?_).trans
    (card_le_card (image_subset_image inter_subset_left))
  intro x hx x' hx' he
  have hxC := (mem_inter.1 hx).2
  have hx'C := (mem_inter.1 hx').2
  have hout := extNbhd_eq_iff.1 he
  have hZ : ∀ y ∈ Zc, G.Adj x y ↔ G.Adj x' y := fun y hy =>
    hout y (fun hyW => disjoint_left.1 hW hyW hy)
  have hall := same_nbrs_of_span hspan hxC hx'C hZ
  rw [extNbhd_eq_iff]
  intro z hz
  by_cases hzW : z ∈ W
  · have hzC : z ∉ C := fun hzC => hz (mem_inter.2 ⟨hzW, hzC⟩)
    exact hall z hzC
  · exact hout z hzW

/-- A set of vertices of `Cᶜ` of size at most the dimension whose neighborhood vectors span the odd
neighborhoods on side `C` (a column basis, resp. a row basis, of the cut matrix). -/
lemma exists_spanning (C : Finset V) :
    ∃ Zc : Finset V, Zc ⊆ Cᶜ ∧ Zc.card ≤ finrank (ZMod 2) (oddSpace G C) ∧
      oddSpace G C ≤ Submodule.span (ZMod 2) (nbVec G C '' ↑Zc) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) (fun y : {y // y ∉ C} => nbVec G C y)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hodd : oddSpace G C =
      Submodule.span (ZMod 2) (Set.range fun y : {y // y ∉ C} => nbVec G C y) := by
    rw [oddSpace]
    congr 1
    ext v
    simp
  refine ⟨univ.image (fun i => (a i).1), ?_, ?_, ?_⟩
  · intro y hy
    simp only [mem_image, mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    exact mem_compl.2 (a i).2
  · calc _ ≤ (univ : Finset κ).card := card_image_le
      _ = Fintype.card κ := card_univ
      _ = finrank (ZMod 2) (Submodule.span (ZMod 2)
            (Set.range ((fun y : {y // y ∉ C} => nbVec G C y) ∘ a))) :=
          (finrank_span_eq_card hli).symm
      _ = finrank (ZMod 2) (oddSpace G C) := by rw [hspan, hodd]
  · rw [hodd, ← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(a i).1, by simp, rfl⟩

/-- The marked leaves `Z = Z_A ∪ Z_B` (row and column bases of the cut matrix) and Claim 4.2. -/
theorem exists_basis_leaves (A : Finset V) :
    ∃ Z : Finset V, Z.card ≤ 2 * cutRank G A ∧
      ∀ W : Finset V, Disjoint W Z →
        outCompl G (W ∩ A) ≤ outCompl G W ∧ outCompl G (W ∩ Aᶜ) ≤ outCompl G W := by
  obtain ⟨ZB, -, hZB, hspanB⟩ := exists_spanning (G := G) A
  obtain ⟨ZA, -, hZA, hspanA⟩ := exists_spanning (G := G) Aᶜ
  rw [finrank_oddSpace] at hZB
  rw [finrank_oddSpace_compl] at hZA
  refine ⟨ZA ∪ ZB, (card_union_le _ _).trans (by omega), fun W hW => ⟨?_, ?_⟩⟩
  · exact outCompl_inter_le hspanB (disjoint_of_subset_right subset_union_right hW)
  · exact outCompl_inter_le hspanA (disjoint_of_subset_right subset_union_left hW)

/-! ## Marked clusters and path nodes -/

section Marks

variable (O : Finset (Finset V)) (Z : Finset V)

/-- `L` is the lowest common ancestor of the marked leaves below it. -/
def IsLca (L : Finset V) : Prop :=
  (L ∩ Z).Nonempty ∧ ∀ M ∈ O, M ⊂ L → ¬ L ∩ Z ⊆ M

/-- Marked clusters: the root and the lowest common ancestors of nonempty sets of marked leaves
(this is the closure of the root and the marked leaves under lowest common ancestors). -/
def IsMarked (L : Finset V) : Prop :=
  L = univ ∨ IsLca O Z L

/-- Path nodes: non-root unmarked clusters meeting `Z`. -/
def IsPathNode (L : Finset V) : Prop :=
  L ≠ univ ∧ (L ∩ Z).Nonempty ∧ ¬ IsMarked O Z L

instance (L : Finset V) : Decidable (IsLca O Z L) := by unfold IsLca; infer_instance
instance (L : Finset V) : Decidable (IsMarked O Z L) := by unfold IsMarked; infer_instance
instance (L : Finset V) : Decidable (IsPathNode O Z L) := by unfold IsPathNode; infer_instance

/-- The number of marked clusters inside `L`. -/
def markCount (L : Finset V) : ℕ :=
  ∑ M ∈ O.filter (· ⊆ L), if IsMarked O Z M then 1 else 0

end Marks

section Counting

variable {O : Finset (Finset V)} {Z : Finset V}

omit [Fintype V] in
lemma not_isLca_of_disjoint {M : Finset V} (h : Disjoint M Z) : ¬ IsLca O Z M := by
  rintro ⟨⟨x, hx⟩, -⟩
  rw [mem_inter] at hx
  exact disjoint_left.1 h hx.1 hx.2

/-- A cluster with two children meeting `Z` is a lowest common ancestor of marked leaves. -/
lemma isLca_of_children (hO : IsHier univ O) {L L₁ L₂ : Finset V} (hL₁ : L₁ ∈ O) (hL₂ : L₂ ∈ O)
    (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) (h1 : (L₁ ∩ Z).Nonempty) (h2 : (L₂ ∩ Z).Nonempty) :
    IsLca O Z L := by
  refine ⟨h1.mono (inter_subset_inter_right (hu ▸ subset_union_left)), fun M hM hML hsub => ?_⟩
  rcases hO.subset_child hL₁ hL₂ hu hM hML with h3 | h3
  · obtain ⟨z, hz⟩ := h2
    rw [mem_inter] at hz
    have : z ∈ L₁ := h3 (hsub (mem_inter.2 ⟨hu ▸ mem_union_right _ hz.1, hz.2⟩))
    exact disjoint_left.1 hd this hz.1
  · obtain ⟨z, hz⟩ := h1
    rw [mem_inter] at hz
    have : z ∈ L₂ := h3 (hsub (mem_inter.2 ⟨hu ▸ mem_union_left _ hz.1, hz.2⟩))
    exact disjoint_left.1 hd hz.1 this

omit [Fintype V] in
/-- A cluster whose marked leaves all lie in one child is not a lowest common ancestor. -/
lemma not_isLca_of_child {L L₁ : Finset V} (hL₁ : L₁ ∈ O) (hlt : L₁ ⊂ L) (hsub : L ∩ Z ⊆ L₁) :
    ¬ IsLca O Z L :=
  fun h => h.2 L₁ hL₁ hlt hsub

lemma sum_lca_eq_zero (_hO : IsHier univ O) {L : Finset V} (hLZ : Disjoint L Z) :
    ∑ M ∈ O.filter (· ⊆ L), (if IsLca O Z M then 1 else 0) = 0 := by
  apply sum_eq_zero
  intro M hM
  rw [ite_eq_right (not_isLca_of_disjoint (disjoint_of_subset_left (mem_filter.1 hM).2 hLZ))]

/-- In the subtree of a cluster meeting `Z`, at most `2|L ∩ Z| - 1` clusters are lowest common
ancestors of their marked leaves. -/
lemma sum_lca_le (hO : IsHier univ O) :
    ∀ L ∈ O, (L ∩ Z).Nonempty →
      (∑ M ∈ O.filter (· ⊆ L), if IsLca O Z M then 1 else 0) + 1 ≤ 2 * (L ∩ Z).card := by
  refine hO.induction_on ?_ ?_
  · intro v hv hvZ
    rw [hO.sum_filter_subset_leaf _ hv]
    have : 1 ≤ ({v} ∩ Z).card := card_pos.2 hvZ
    split_ifs <;> omega
  · intro L hL L₁ hL₁ L₂ hL₂ hd hu ih₁ ih₂ hLZ
    rw [hO.sum_filter_subset_node _ hL hL₁ hL₂ hd hu]
    have hcard : (L ∩ Z).card = (L₁ ∩ Z).card + (L₂ ∩ Z).card := by
      rw [← hu, union_inter_distrib_right, card_union_of_disjoint
        (disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hd))]
    by_cases h1 : (L₁ ∩ Z).Nonempty <;> by_cases h2 : (L₂ ∩ Z).Nonempty
    · have := ih₁ h1
      have := ih₂ h2
      rw [ite_eq_left (isLca_of_children hO hL₁ hL₂ hd hu h1 h2)]
      omega
    · have h2' : Disjoint L₂ Z := by
        rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 h2
      have := ih₁ h1
      rw [sum_lca_eq_zero hO h2', ite_eq_right]
      · have : (L₂ ∩ Z).card = 0 := by rw [not_nonempty_iff_eq_empty.1 h2, card_empty]
        omega
      · apply not_isLca_of_child hL₁ (hu ▸ hO.ssubset_of_child_left hL₂ hd)
        intro z hz
        rw [mem_inter, ← hu, mem_union] at hz
        rcases hz.1 with h | h
        · exact h
        · exact absurd ⟨z, mem_inter.2 ⟨h, hz.2⟩⟩ h2
    · have h1' : Disjoint L₁ Z := by
        rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 h1
      have := ih₂ h2
      rw [sum_lca_eq_zero hO h1', ite_eq_right]
      · have : (L₁ ∩ Z).card = 0 := by rw [not_nonempty_iff_eq_empty.1 h1, card_empty]
        omega
      · apply not_isLca_of_child hL₂ (hu ▸ hO.ssubset_of_child_right hL₁ hd)
        intro z hz
        rw [mem_inter, ← hu, mem_union] at hz
        rcases hz.1 with h | h
        · exact absurd ⟨z, mem_inter.2 ⟨h, hz.2⟩⟩ h1
        · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hLZ
      rw [mem_inter, ← hu, mem_union] at hz
      rcases hz.1 with h | h
      · exact h1 ⟨z, mem_inter.2 ⟨h, hz.2⟩⟩
      · exact h2 ⟨z, mem_inter.2 ⟨h, hz.2⟩⟩

/-- `m ≤ 2|Z| + 1`. -/
lemma markCount_univ_le (hO : IsHier univ O) : markCount O Z univ ≤ 2 * Z.card + 1 := by
  unfold markCount
  have hle : ∀ M ∈ O.filter (· ⊆ (univ : Finset V)),
      (if IsMarked O Z M then 1 else 0) ≤ (if M = univ then 1 else 0) + (if IsLca O Z M then 1 else 0) := by
    intro M _
    unfold IsMarked
    split_ifs <;> simp_all
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib]
  have h1 : ∑ M ∈ O.filter (· ⊆ (univ : Finset V)), (if M = univ then 1 else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split_ifs <;> omega
  by_cases hZ : (univ ∩ Z).Nonempty
  · have := sum_lca_le (Z := Z) hO univ hO.top_mem hZ
    rw [univ_inter] at this
    omega
  · have hd : Disjoint (univ : Finset V) Z := by
      rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hZ
    rw [sum_lca_eq_zero hO hd]
    omega

end Counting

/-! ## The rebuilding -/

section Rebuild

variable {k : ℕ} {A : Finset V} {O : Finset (Finset V)} {Z : Finset V}

variable (G) in
/-- A rebuilt tree on the cluster `L`: a hierarchy on `L` of width at most `k` that does not
increase the number of minimal `C`-mixed nodes for any `C` inside one side of the cut. -/
def Good (k : ℕ) (A : Finset V) (O : Finset (Finset V)) (L : Finset V) (H' : Finset (Finset V)) :
    Prop :=
  IsHier L H' ∧ (∀ M ∈ H', outCompl G M ≤ k) ∧
    ∀ C, (C ⊆ A ∨ C ⊆ Aᶜ) → hcount H' C ≤ hcount (O.filter (· ⊆ L)) C

/-- The restrictions of a side subtree. -/
lemma restr_good (hO : IsHier univ O) (hw : ∀ L ∈ O, outCompl G L ≤ k)
    (hRS : ∀ W, Disjoint W Z → outCompl G (W ∩ A) ≤ outCompl G W ∧
      outCompl G (W ∩ Aᶜ) ≤ outCompl G W)
    {F Y : Finset V} (hF : F ∈ O) (hFZ : Disjoint F Z) (hY : Y = A ∨ Y = Aᶜ)
    (hne : (F ∩ Y).Nonempty) :
    IsHier (F ∩ Y) (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Y)) ∧
      ∀ M ∈ IsHier.restr (O.filter (· ⊆ F)) (F ∩ Y), outCompl G M ≤ k ∧ M ⊆ Y := by
  refine ⟨(hO.sub hF).restrict inter_subset_left hne, fun M hM => ?_⟩
  obtain ⟨⟨M₀, hM₀, rfl⟩, -⟩ := IsHier.mem_restr.1 hM
  obtain ⟨hM₀O, hM₀F⟩ := mem_filter.1 hM₀
  have e : M₀ ∩ (F ∩ Y) = M₀ ∩ Y := by
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hM₀F h1, h3⟩
  rw [e]
  refine ⟨?_, inter_subset_right⟩
  have hdis : Disjoint M₀ Z := disjoint_of_subset_left hM₀F hFZ
  rcases hY with rfl | rfl
  · exact (hRS M₀ hdis).1.trans (hw M₀ hM₀O)
  · exact (hRS M₀ hdis).2.trans (hw M₀ hM₀O)

lemma hcount_restr_zero_of_disjoint (hO : IsHier univ O) {F Y C : Finset V} (hF : F ∈ O)
    (hne : (F ∩ Y).Nonempty) (hYC : Disjoint Y C) :
    hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Y)) C = 0 := by
  apply hcount_eq_zero_of_forall
  intro M hM
  have := ((hO.sub hF).restrict inter_subset_left hne).subset_top M hM
  exact not_mixed_of_disjoint (disjoint_of_subset_left (this.trans inter_subset_right) hYC)

/-- The comparison used in Claim 4.4 for a side subtree replaced by its restrictions. -/
lemma key_restr (hO : IsHier univ O) {F Y C : Finset V} (hF : F ∈ O) (hne : (F ∩ Y).Nonempty)
    (hCY : C ⊆ Y) :
    hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Y)) C +
        (if Mixed C F ∧ ¬ Mixed C (F ∩ Y) then 1 else 0) ≤
      hcount (O.filter (· ⊆ F)) C := by
  have hsub := hO.sub hF
  split_ifs with hc
  · obtain ⟨hm, hnm⟩ := hc
    have hFYC : F ∩ Y ⊆ C := by
      by_contra hns
      apply hnm
      rw [mixed_iff] at hm ⊢
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := hm
      rw [not_subset] at hns
      obtain ⟨y, hy, hyC⟩ := hns
      exact ⟨⟨x, mem_inter.2 ⟨hx, hCY hxC⟩, hxC⟩, ⟨y, hy, hyC⟩⟩
    have h0 : hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Y)) C = 0 := by
      apply hcount_eq_zero_of_forall
      intro M hM
      exact not_mixed_of_subset
        (((hsub.restrict inter_subset_left hne).subset_top M hM).trans hFYC)
    rw [h0, zero_add]
    exact hO.one_le_hcount_sub hF hm
  · rw [add_zero]
    exact hsub.hcount_restr_le _ _

lemma inter_union_inter_compl (F A : Finset V) : (F ∩ A) ∪ (F ∩ Aᶜ) = F := by
  rw [← inter_union_distrib_left, union_compl, inter_univ]

lemma disjoint_inter_inter_compl (F A : Finset V) : Disjoint (F ∩ A) (F ∩ Aᶜ) :=
  disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right disjoint_compl_right)

lemma inter_compl_nonempty_of_mixed {A F : Finset V} (hm : Mixed A F) : (F ∩ Aᶜ).Nonempty := by
  obtain ⟨x, hx⟩ := hm.2
  exact ⟨x, by rw [mem_sdiff] at hx; exact mem_inter.2 ⟨hx.1, mem_compl.2 hx.2⟩⟩

/-- A side subtree (disjoint from the marked leaves) is replaced by its two restrictions joined
under a new root if it meets both sides of the cut, and kept otherwise. -/
lemma side_root (hO : IsHier univ O) (hw : ∀ L ∈ O, outCompl G L ≤ k)
    (hRS : ∀ W, Disjoint W Z → outCompl G (W ∩ A) ≤ outCompl G W ∧
      outCompl G (W ∩ Aᶜ) ≤ outCompl G W)
    {F : Finset V} (hF : F ∈ O) (hFZ : Disjoint F Z) :
    ∃ H', Good G k A O F H' ∧ hcount H' A ≤ 1 := by
  by_cases hm : Mixed A F
  · have hneA : (F ∩ A).Nonempty := hm.1
    have hneB : (F ∩ Aᶜ).Nonempty := inter_compl_nonempty_of_mixed hm
    obtain ⟨hRA, hRAw⟩ := restr_good hO hw hRS hF hFZ (Or.inl rfl) hneA
    obtain ⟨hRB, hRBw⟩ := restr_good hO hw hRS hF hFZ (Or.inr rfl) hneB
    have hdAB := disjoint_inter_inter_compl F A
    have hFAB := inter_union_inter_compl F A
    have hJ := IsHier.join_spec hRA hRB hdAB
    rw [hFAB] at hJ
    refine ⟨_, ⟨hJ, ?_, ?_⟩, ?_⟩
    · intro M hM
      rcases IsHier.mem_join.1 hM with rfl | hM | hM
      · rw [hFAB]; exact hw F hF
      · exact (hRAw M hM).1
      · exact (hRBw M hM).1
    · intro C hC
      rw [IsHier.hcount_join hRA hRB hdAB]
      rcases hC with hC | hC
      · have h0 := hcount_restr_zero_of_disjoint hO hF hneB
          (disjoint_of_subset_right hC disjoint_compl_left)
        have hk := key_restr hO hF hneA hC
        rw [h0]
        have : topInd C (F ∩ A) (F ∩ Aᶜ) ≤
            (if Mixed C F ∧ ¬ Mixed C (F ∩ A) then 1 else 0) := by
          unfold topInd
          simp only [hFAB]
          split_ifs <;> simp_all
        omega
      · have h0 := hcount_restr_zero_of_disjoint hO hF hneA
          (disjoint_of_subset_right hC disjoint_compl_right)
        have hk := key_restr hO hF hneB hC
        rw [h0]
        have : topInd C (F ∩ A) (F ∩ Aᶜ) ≤
            (if Mixed C F ∧ ¬ Mixed C (F ∩ Aᶜ) then 1 else 0) := by
          unfold topInd
          simp only [hFAB]
          split_ifs <;> simp_all
        omega
    · rw [IsHier.hcount_join hRA hRB hdAB]
      have h1 := hcount_restr_zero_of_disjoint hO hF hneB (C := A) disjoint_compl_left
      rw [hcount_eq_zero_of_forall (fun M hM => not_mixed_of_subset (hRAw M hM).2), h1]
      have : topInd A (F ∩ A) (F ∩ Aᶜ) ≤ 1 := by unfold topInd; split_ifs <;> omega
      omega
  · refine ⟨O.filter (· ⊆ F), ⟨hO.sub hF, fun M hM => hw M (mem_filter.1 hM).1,
      fun C _ => le_rfl⟩, ?_⟩
    rw [hcount_eq_zero_of_forall]
    · omega
    · intro M hM hMm
      exact hm (hMm.mono (mem_filter.1 hM).2)

/-- The two new roots created when the restrictions are attached one at a time contribute at
most one minimal `C`-mixed node, and only if all leaves of the restriction on the side of `C` lie
in `C`. -/
lemma topInd_pair_le {C C' D F P : Finset V} (hCC' : C ⊆ C') (hP : P = C' ∨ P = C'ᶜ)
    (hDne : D.Nonempty) (hDC : Disjoint D C) (hFP : (F ∩ P).Nonempty) (hFQ : (F ∩ Pᶜ).Nonempty) :
    topInd C D (F ∩ P) + topInd C (D ∪ (F ∩ P)) (F ∩ Pᶜ) ≤
      (if Mixed C F ∧ ¬ Mixed C (F ∩ C') then 1 else 0) := by
  unfold topInd
  rcases hP with rfl | rfl
  · -- the first restriction is on the side of `C`
    have hT2 : ¬ (Mixed C (D ∪ (F ∩ P) ∪ (F ∩ Pᶜ)) ∧ ¬ Mixed C (D ∪ (F ∩ P)) ∧
        ¬ Mixed C (F ∩ Pᶜ)) := by
      rintro ⟨hm, hn, -⟩
      apply hn
      rw [mixed_iff] at hm ⊢
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := hm
      obtain ⟨d, hd⟩ := hDne
      refine ⟨⟨x, ?_, hxC⟩, ⟨d, mem_union_left _ hd, disjoint_left.1 hDC hd⟩⟩
      simp only [mem_union, mem_inter, mem_compl] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact absurd hxC (disjoint_left.1 hDC hx)
      · exact Or.inr hx
      · exact absurd (hCC' hxC) hx.2
    rw [ite_eq_right hT2, add_zero]
    by_cases h1 : Mixed C (D ∪ (F ∩ P)) ∧ ¬ Mixed C D ∧ ¬ Mixed C (F ∩ P)
    · have h2 : Mixed C F ∧ ¬ Mixed C (F ∩ P) := by
        obtain ⟨hm, -, hn⟩ := h1
        refine ⟨?_, hn⟩
        rw [mixed_iff] at hm ⊢
        obtain ⟨⟨x, hx, hxC⟩, -⟩ := hm
        have hxF : x ∈ F ∩ P := by
          rcases mem_union.1 hx with hx | hx
          · exact absurd hxC (disjoint_left.1 hDC hx)
          · exact hx
        obtain ⟨y, hy⟩ := hFQ
        exact ⟨⟨x, (mem_inter.1 hxF).1, hxC⟩,
          ⟨y, (mem_inter.1 hy).1, fun hyC => (mem_compl.1 (mem_inter.1 hy).2) (hCC' hyC)⟩⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      exact Nat.zero_le _
  · -- the first restriction is on the other side
    have hT1 : ¬ (Mixed C (D ∪ (F ∩ C'ᶜ)) ∧ ¬ Mixed C D ∧ ¬ Mixed C (F ∩ C'ᶜ)) := by
      rintro ⟨hm, -, -⟩
      rw [mixed_iff] at hm
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := hm
      rcases mem_union.1 hx with hx | hx
      · exact disjoint_left.1 hDC hx hxC
      · exact (mem_compl.1 (mem_inter.1 hx).2) (hCC' hxC)
    rw [ite_eq_right hT1, zero_add]
    simp only [compl_compl]
    by_cases h1 : Mixed C (D ∪ (F ∩ C'ᶜ) ∪ (F ∩ C')) ∧ ¬ Mixed C (D ∪ (F ∩ C'ᶜ)) ∧
        ¬ Mixed C (F ∩ C')
    · have h2 : Mixed C F ∧ ¬ Mixed C (F ∩ C') := by
        obtain ⟨hm, -, hn⟩ := h1
        refine ⟨?_, hn⟩
        rw [mixed_iff] at hm ⊢
        obtain ⟨⟨x, hx, hxC⟩, -⟩ := hm
        have hxF : x ∈ F ∩ C' := by
          simp only [mem_union, mem_inter, mem_compl] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact absurd hxC (disjoint_left.1 hDC hx)
          · exact absurd (hCC' hxC) hx.2
          · exact hx
        obtain ⟨y, hy⟩ := hFP
        exact ⟨⟨x, (mem_inter.1 hxF).1, hxC⟩,
          ⟨y, (mem_inter.1 hy).1, fun hyC => (mem_compl.1 (mem_inter.1 hy).2) (hCC' hyC)⟩⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      exact Nat.zero_le _

lemma not_mixed_of_side {A M Y : Finset V} (hY : Y = A ∨ Y = Aᶜ) (hM : M ⊆ Y) : ¬ Mixed A M := by
  rcases hY with rfl | rfl
  · exact not_mixed_of_subset hM
  · exact not_mixed_of_disjoint (disjoint_of_subset_left hM disjoint_compl_left)

/-- The rebuilding step at a path node with lower cluster `D` and side subtree `F`. -/
lemma path_node (hO : IsHier univ O) (hw : ∀ L ∈ O, outCompl G L ≤ k)
    (hRS : ∀ W, Disjoint W Z → outCompl G (W ∩ A) ≤ outCompl G W ∧
      outCompl G (W ∩ Aᶜ) ≤ outCompl G W)
    {L D F : Finset V} (hL : L ∈ O) (hD : D ∈ O) (hF : F ∈ O)
    (hdDF : Disjoint D F) (hu : D ∪ F = L) (hFZ : Disjoint F Z) {HD : Finset (Finset V)}
    (hHD : Good G k A O D HD) :
    ∃ H', Good G k A O L H' ∧
      hcount H' A ≤ hcount HD A +
        (if (recF G A D, recD G A D) ≠ (recF G A L, recD G A L) then 1 else 0) +
        (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) := by
  obtain ⟨hHDh, hHDw, hHDc⟩ := hHD
  have hsubD := hO.sub hD
  have hsubF := hO.sub hF
  have hcountOL : ∀ C, hcount (O.filter (· ⊆ L)) C =
      hcount (O.filter (· ⊆ D)) C + hcount (O.filter (· ⊆ F)) C + topInd C D F := by
    intro C
    rw [hO.filter_subset_eq_join hL hD hF hdDF hu, IsHier.hcount_join hsubD hsubF hdDF]
  have hLk : outCompl G (D ∪ F) ≤ k := by rw [hu]; exact hw L hL
  by_cases hmF : Mixed A F
  · have hneA : (F ∩ A).Nonempty := hmF.1
    have hneB : (F ∩ Aᶜ).Nonempty := inter_compl_nonempty_of_mixed hmF
    by_cases hser : Mixed A D ∧
        (outCompl G (D ∪ (F ∩ A)) ≤ k ∨ outCompl G (D ∪ (F ∩ Aᶜ)) ≤ k)
    · -- attach the two restrictions one at a time
      obtain ⟨hmD, hq⟩ := hser
      obtain ⟨P, hPA, hqP⟩ : ∃ P, (P = A ∨ P = Aᶜ) ∧ outCompl G (D ∪ (F ∩ P)) ≤ k := by
        rcases hq with hq | hq
        · exact ⟨A, Or.inl rfl, hq⟩
        · exact ⟨Aᶜ, Or.inr rfl, hq⟩
      have hQA : Pᶜ = A ∨ Pᶜ = Aᶜ := by
        rcases hPA with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (compl_compl A)
      have hneP : (F ∩ P).Nonempty := by rcases hPA with rfl | rfl <;> assumption
      have hneQ : (F ∩ Pᶜ).Nonempty := by
        rcases hPA with rfl | rfl
        · exact hneB
        · rw [compl_compl]; exact hneA
      obtain ⟨hRP, hRPw⟩ := restr_good hO hw hRS hF hFZ hPA hneP
      obtain ⟨hRQ, hRQw⟩ := restr_good hO hw hRS hF hFZ hQA hneQ
      have hd1 : Disjoint D (F ∩ P) := disjoint_of_subset_right inter_subset_left hdDF
      have hd2 : Disjoint (D ∪ (F ∩ P)) (F ∩ Pᶜ) :=
        disjoint_union_left.2 ⟨disjoint_of_subset_right inter_subset_left hdDF,
          disjoint_inter_inter_compl F P⟩
      have hT1u : D ∪ (F ∩ P) ∪ (F ∩ Pᶜ) = L := by
        rw [union_assoc, inter_union_inter_compl, hu]
      have hJ1 := IsHier.join_spec hHDh hRP hd1
      have hJ2 := IsHier.join_spec hJ1 hRQ hd2
      rw [hT1u] at hJ2
      refine ⟨_, ⟨hJ2, ?_, ?_⟩, ?_⟩
      · intro M hM
        rcases IsHier.mem_join.1 hM with rfl | hM | hM
        · rw [hT1u]; exact hw L hL
        · rcases IsHier.mem_join.1 hM with rfl | hM | hM
          · exact hqP
          · exact hHDw M hM
          · exact (hRPw M hM).1
        · exact (hRQw M hM).1
      · intro C hC
        rw [IsHier.hcount_join hJ1 hRQ hd2, IsHier.hcount_join hHDh hRP hd1, hcountOL C]
        have hD' := hHDc C hC
        obtain ⟨C', hC'A, hCC'⟩ : ∃ C', (C' = A ∨ C' = Aᶜ) ∧ C ⊆ C' := by
          rcases hC with hC | hC
          · exact ⟨A, Or.inl rfl, hC⟩
          · exact ⟨Aᶜ, Or.inr rfl, hC⟩
        have hPC' : P = C' ∨ P = C'ᶜ := by
          rcases hPA with rfl | rfl <;> rcases hC'A with rfl | rfl <;> simp
        have hRest : hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ P)) C +
            hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Pᶜ)) C +
            (if Mixed C F ∧ ¬ Mixed C (F ∩ C') then 1 else 0) ≤
            hcount (O.filter (· ⊆ F)) C := by
          rcases hPC' with rfl | rfl
          · have h0 := hcount_restr_zero_of_disjoint hO hF hneQ
              (disjoint_of_subset_right hCC' disjoint_compl_left)
            have hk := key_restr hO hF hneP hCC'
            omega
          · have h0 := hcount_restr_zero_of_disjoint hO hF hneP
              (disjoint_of_subset_right hCC' disjoint_compl_left)
            have hneC' : (F ∩ C').Nonempty := by rwa [compl_compl] at hneQ
            have hk := key_restr hO hF hneC' hCC'
            simp only [compl_compl] at *
            omega
        by_cases hDC : (D ∩ C).Nonempty
        · have hmDC : Mixed C D := by
            refine ⟨hDC, ?_⟩
            -- `D` meets the side of the cut not containing `C`
            have hDC'' : (D ∩ C'ᶜ).Nonempty := by
              rcases hC'A with rfl | rfl
              · exact inter_compl_nonempty_of_mixed hmD
              · rw [compl_compl]; exact hmD.1
            obtain ⟨x, hx⟩ := hDC''
            rw [mem_inter, mem_compl] at hx
            exact ⟨x, mem_sdiff.2 ⟨hx.1, fun hxC => hx.2 (hCC' hxC)⟩⟩
          have t1 : topInd C D (F ∩ P) = 0 := by
            unfold topInd; rw [ite_eq_right]; rintro ⟨-, h, -⟩; exact h hmDC
          have t2 : topInd C (D ∪ (F ∩ P)) (F ∩ Pᶜ) = 0 := by
            unfold topInd; rw [ite_eq_right]; rintro ⟨-, h, -⟩; exact h (hmDC.mono subset_union_left)
          have : 0 ≤ (if Mixed C F ∧ ¬ Mixed C (F ∩ C') then 1 else 0) := Nat.zero_le _
          omega
        · have hDCd : Disjoint D C := by
            rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hDC
          have := topInd_pair_le hCC' hPC' (hO.nonempty D hD) hDCd hneP hneQ
          omega
      · rw [IsHier.hcount_join hJ1 hRQ hd2, IsHier.hcount_join hHDh hRP hd1]
        have h1 : hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ P)) A = 0 :=
          hcount_eq_zero_of_forall fun M hM => not_mixed_of_side hPA (hRPw M hM).2
        have h2 : hcount (IsHier.restr (O.filter (· ⊆ F)) (F ∩ Pᶜ)) A = 0 :=
          hcount_eq_zero_of_forall fun M hM => not_mixed_of_side hQA (hRQw M hM).2
        have t1 : topInd A D (F ∩ P) = 0 := by
          unfold topInd; rw [ite_eq_right]; rintro ⟨-, h, -⟩; exact h hmD
        have t2 : topInd A (D ∪ (F ∩ P)) (F ∩ Pᶜ) = 0 := by
          unfold topInd; rw [ite_eq_right]; rintro ⟨-, h, -⟩; exact h (hmD.mono subset_union_left)
        omega
    · -- attach the two restrictions as a whole
      obtain ⟨HF, ⟨hHFh, hHFw, hHFc⟩, hHFA⟩ := side_root hO hw hRS hF hFZ
      have hJ := IsHier.join_spec hHDh hHFh hdDF
      rw [hu] at hJ
      refine ⟨_, ⟨hJ, ?_, ?_⟩, ?_⟩
      · intro M hM
        rcases IsHier.mem_join.1 hM with rfl | hM | hM
        · exact hLk
        · exact hHDw M hM
        · exact hHFw M hM
      · intro C hC
        rw [IsHier.hcount_join hHDh hHFh hdDF, hcountOL C]
        have := hHDc C hC
        have := hHFc C hC
        omega
      · rw [IsHier.hcount_join hHDh hHFh hdDF]
        have t : topInd A D F = 0 := by
          unfold topInd; rw [ite_eq_right]; rintro ⟨-, -, h⟩; exact h hmF
        have key : 1 ≤ (if (recF G A D, recD G A D) ≠ (recF G A L, recD G A L) then 1 else 0) +
            (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) := by
          by_cases hmD : Mixed A D
          · have hrc : (recF G A D, recD G A D) ≠ (recF G A L, recD G A L) := by
              intro he
              simp only [Prod.mk.injEq] at he
              have hf : recF G A D = recF G A (D ∪ F) := by rw [hu]; exact he.1
              have hd : recD G A D = recD G A (D ∪ F) := by rw [hu]; exact he.2
              exact hser ⟨hmD, serialize A D F (hw D hD) hLk hf hd⟩
            rw [ite_eq_left hrc]
            omega
          · have hmL : Mixed A L := hmF.mono (by rw [← hu]; exact subset_union_right)
            have h2 : (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) = 1 := ite_eq_left ⟨hmD, hmL⟩
            omega
        omega
  · -- the side subtree lies on one side: keep it
    have hJ := IsHier.join_spec hHDh hsubF hdDF
    rw [hu] at hJ
    refine ⟨_, ⟨hJ, ?_, ?_⟩, ?_⟩
    · intro M hM
      rcases IsHier.mem_join.1 hM with rfl | hM | hM
      · exact hLk
      · exact hHDw M hM
      · exact hw M (mem_filter.1 hM).1
    · intro C hC
      rw [IsHier.hcount_join hHDh hsubF hdDF, hcountOL C]
      have := hHDc C hC
      omega
    · rw [IsHier.hcount_join hHDh hsubF hdDF]
      have h0 : hcount (O.filter (· ⊆ F)) A = 0 :=
        hcount_eq_zero_of_forall fun M hM hMm => hmF (hMm.mono (mem_filter.1 hM).2)
      have : topInd A D F ≤ (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) := by
        unfold topInd
        simp only [hu]
        split_ifs <;> simp_all
      omega

variable (G A O Z) in
/-- `M` is a path node whose edge to its lower cluster changes the record. -/
def PNrc (M : Finset V) : Prop :=
  IsPathNode O Z M ∧ ∃ D ∈ O, IsHier.par O D = M ∧ (D ∩ Z).Nonempty ∧ D ≠ univ ∧
    (recF G A D, recD G A D) ≠ (recF G A M, recD G A M)

noncomputable instance (M : Finset V) : Decidable (PNrc G A O Z M) := by
  unfold PNrc; infer_instance

variable (G A O Z) in
/-- The number of path nodes inside `L` whose lower edge changes the record. -/
noncomputable def pnCount (L : Finset V) : ℕ :=
  ∑ M ∈ O.filter (· ⊆ L), if PNrc G A O Z M then 1 else 0

lemma markCount_zero (_hO : IsHier univ O) {F : Finset V} (hFZ : Disjoint F Z) (hFu : F ≠ univ) :
    markCount O Z F = 0 := by
  unfold markCount
  apply sum_eq_zero
  intro M hM
  rw [ite_eq_right]
  rintro (h | h)
  · exact hFu (subset_antisymm (subset_univ F) (h ▸ (mem_filter.1 hM).2))
  · exact not_isLca_of_disjoint (disjoint_of_subset_left (mem_filter.1 hM).2 hFZ) h

lemma pnCount_zero {F : Finset V} (hFZ : Disjoint F Z) : pnCount G A O Z F = 0 := by
  unfold pnCount
  apply sum_eq_zero
  intro M hM
  rw [ite_eq_right]
  rintro ⟨⟨-, ⟨z, hz⟩, -⟩, -⟩
  rw [mem_inter] at hz
  exact disjoint_left.1 hFZ ((mem_filter.1 hM).2 hz.1) hz.2

/-- The rebuilding step at a path node, with the counting. -/
lemma path_case (hO : IsHier univ O) (hw : ∀ L ∈ O, outCompl G L ≤ k)
    (hRS : ∀ W, Disjoint W Z → outCompl G (W ∩ A) ≤ outCompl G W ∧
      outCompl G (W ∩ Aᶜ) ≤ outCompl G W)
    {L D F : Finset V} (hL : L ∈ O) (hD : D ∈ O) (hF : F ∈ O) (hdDF : Disjoint D F)
    (hu : D ∪ F = L) (hFZ : Disjoint F Z) (hDZ : (D ∩ Z).Nonempty) (hpath : IsPathNode O Z L)
    (ihD : ∃ HD, Good G k A O D HD ∧ hcount HD A ≤ 3 * markCount O Z D + pnCount G A O Z D +
      (if IsPathNode O Z D ∧ Mixed A D then 1 else 0)) :
    ∃ H', Good G k A O L H' ∧ hcount H' A ≤ 3 * markCount O Z L + pnCount G A O Z L +
      (if IsPathNode O Z L ∧ Mixed A L then 1 else 0) := by
  obtain ⟨HD, hHD, hbD⟩ := ihD
  obtain ⟨H', hH', hb'⟩ := path_node hO hw hRS hL hD hF hdDF hu hFZ hHD
  refine ⟨H', hH', ?_⟩
  have hFu : F ≠ univ := by
    intro h
    apply hpath.1
    exact subset_antisymm (subset_univ L) (h ▸ (by rw [← hu]; exact subset_union_right))
  have hDu : D ≠ univ := by
    intro h
    apply hpath.1
    exact subset_antisymm (subset_univ L) (h ▸ (by rw [← hu]; exact subset_union_left))
  have hmL : markCount O Z L = markCount O Z D := by
    have := hO.sum_filter_subset_node (fun M => if IsMarked O Z M then 1 else 0) hL hD hF hdDF hu
    unfold markCount
    rw [this, ite_eq_right hpath.2.2]
    have h0 := markCount_zero hO hFZ hFu
    unfold markCount at h0
    rw [h0]
    ring
  have hpL : pnCount G A O Z L = pnCount G A O Z D + (if PNrc G A O Z L then 1 else 0) := by
    have := hO.sum_filter_subset_node (fun M => if PNrc G A O Z M then 1 else 0) hL hD hF hdDF hu
    unfold pnCount
    rw [this]
    have h0 := pnCount_zero (G := G) (A := A) (O := O) hFZ
    unfold pnCount at h0
    rw [h0]
    ring
  have hrc : (if (recF G A D, recD G A D) ≠ (recF G A L, recD G A L) then 1 else 0) ≤
      (if PNrc G A O Z L then 1 else 0) := by
    by_cases h1 : (recF G A D, recD G A D) ≠ (recF G A L, recD G A L)
    · have hp : IsHier.par O D = L :=
        hO.par_child hL hD hF hdDF hu
      rw [ite_eq_left h1, ite_eq_left ⟨hpath, D, hD, hp, hDZ, hDu, h1⟩]
    · rw [ite_eq_right h1]
      exact Nat.zero_le _
  have hmix : (if IsPathNode O Z D ∧ Mixed A D then 1 else 0) +
      (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) ≤
      (if IsPathNode O Z L ∧ Mixed A L then 1 else 0) := by
    by_cases hmD : Mixed A D
    · have hmL' : Mixed A L := hmD.mono (by rw [← hu]; exact subset_union_left)
      have e1 : (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) = 0 := ite_eq_right (fun h => h.1 hmD)
      have e2 : (if IsPathNode O Z L ∧ Mixed A L then 1 else 0) = 1 := ite_eq_left ⟨hpath, hmL'⟩
      have e3 : (if IsPathNode O Z D ∧ Mixed A D then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · have e1 : (if IsPathNode O Z D ∧ Mixed A D then 1 else 0) = 0 := ite_eq_right (fun h => hmD h.2)
      have e2 : (if ¬ Mixed A D ∧ Mixed A L then 1 else 0) ≤
          (if IsPathNode O Z L ∧ Mixed A L then 1 else 0) := by
        by_cases h1 : ¬ Mixed A D ∧ Mixed A L
        · rw [ite_eq_left h1, ite_eq_left ⟨hpath, h1.2⟩]
        · rw [ite_eq_right h1]; exact Nat.zero_le _
      omega
  omega

/-- The rebuilding, by induction over the clusters of `O` meeting `Z` (and the root). -/
theorem rebuild (hO : IsHier univ O) (hw : ∀ L ∈ O, outCompl G L ≤ k)
    (hRS : ∀ W, Disjoint W Z → outCompl G (W ∩ A) ≤ outCompl G W ∧
      outCompl G (W ∩ Aᶜ) ≤ outCompl G W) :
    ∀ L ∈ O, ((L ∩ Z).Nonempty ∨ L = univ) →
      ∃ H', Good G k A O L H' ∧
        hcount H' A ≤ 3 * markCount O Z L + pnCount G A O Z L +
          (if IsPathNode O Z L ∧ Mixed A L then 1 else 0) := by
  refine hO.induction_on ?_ ?_
  · intro v hv _
    refine ⟨O.filter (· ⊆ {v}), ⟨hO.sub (hO.singleton_mem v hv),
      fun M hM => hw M (mem_filter.1 hM).1, fun C _ => le_rfl⟩, ?_⟩
    rw [hcount_eq_zero_of_forall]
    · exact Nat.zero_le _
    · intro M hM hMm
      have hm := hMm.mono (mem_filter.1 hM).2
      rw [mixed_iff] at hm
      obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩ := hm
      rw [mem_singleton] at hx hy
      subst hx; subst hy
      exact hyA hxA
  · intro L hL L₁ hL₁ L₂ hL₂ hd hu ih₁ ih₂ hpre
    have hlt₁ : L₁ ⊂ L := hu ▸ hO.ssubset_of_child_left hL₂ hd
    have hlt₂ : L₂ ⊂ L := hu ▸ hO.ssubset_of_child_right hL₁ hd
    have hL₁ne : L₁ ≠ univ := fun h => hlt₁.2 (h ▸ subset_univ L)
    have hL₂ne : L₂ ≠ univ := fun h => hlt₂.2 (h ▸ subset_univ L)
    have child : ∀ Li ∈ O, Li ≠ univ →
        (((Li ∩ Z).Nonempty ∨ Li = univ) → ∃ H', Good G k A O Li H' ∧
          hcount H' A ≤ 3 * markCount O Z Li + pnCount G A O Z Li +
            (if IsPathNode O Z Li ∧ Mixed A Li then 1 else 0)) →
        ∃ Hi, Good G k A O Li Hi ∧
          hcount Hi A ≤ 3 * markCount O Z Li + pnCount G A O Z Li + 1 := by
      intro Li hLi hLine ih
      by_cases hZi : (Li ∩ Z).Nonempty
      · obtain ⟨Hi, hHi, hb⟩ := ih (Or.inl hZi)
        refine ⟨Hi, hHi, hb.trans ?_⟩
        split_ifs <;> omega
      · have hdis : Disjoint Li Z := by
          rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hZi
        obtain ⟨Hi, hHi, hb⟩ := side_root hO hw hRS hLi hdis
        exact ⟨Hi, hHi, by omega⟩
    by_cases hmk : IsMarked O Z L
    · obtain ⟨H₁, ⟨h₁, w₁, c₁⟩, b₁⟩ := child L₁ hL₁ hL₁ne ih₁
      obtain ⟨H₂, ⟨h₂, w₂, c₂⟩, b₂⟩ := child L₂ hL₂ hL₂ne ih₂
      have hJ := IsHier.join_spec h₁ h₂ hd
      rw [hu] at hJ
      refine ⟨_, ⟨hJ, ?_, ?_⟩, ?_⟩
      · intro M hM
        rcases IsHier.mem_join.1 hM with rfl | hM | hM
        · rw [hu]; exact hw L hL
        · exact w₁ M hM
        · exact w₂ M hM
      · intro C hC
        rw [IsHier.hcount_join h₁ h₂ hd, hO.filter_subset_eq_join hL hL₁ hL₂ hd hu,
          IsHier.hcount_join (hO.sub hL₁) (hO.sub hL₂) hd]
        have := c₁ C hC
        have := c₂ C hC
        omega
      · rw [IsHier.hcount_join h₁ h₂ hd]
        have hm := hO.sum_filter_subset_node (fun M => if IsMarked O Z M then 1 else 0)
          hL hL₁ hL₂ hd hu
        have hp := hO.sum_filter_subset_node (fun M => if PNrc G A O Z M then 1 else 0)
          hL hL₁ hL₂ hd hu
        have hpn : ¬ PNrc G A O Z L := fun h => h.1.2.2 hmk
        have hnp : ¬ (IsPathNode O Z L ∧ Mixed A L) := fun h => h.1.2.2 hmk
        simp only [ite_eq_left hmk, ite_eq_right hpn] at hm hp
        rw [ite_eq_right hnp]
        unfold markCount pnCount at b₁ b₂ ⊢
        have : topInd A L₁ L₂ ≤ 1 := by unfold topInd; split_ifs <;> omega
        omega
    · have hLne : L ≠ univ := fun h => hmk (Or.inl h)
      have hLZ : (L ∩ Z).Nonempty := hpre.resolve_right hLne
      have hpath : IsPathNode O Z L := ⟨hLne, hLZ, hmk⟩
      have hnl : ¬ IsLca O Z L := fun h => hmk (Or.inr h)
      unfold IsLca at hnl
      push Not at hnl
      obtain ⟨M, hM, hML, hsub⟩ := hnl hLZ
      rcases hO.subset_child hL₁ hL₂ hu hM hML with h1 | h1
      · -- the marked leaves lie in `L₁`
        have hL₂Z : Disjoint L₂ Z := by
          rw [disjoint_left]
          intro z hz hzZ
          have : z ∈ L₁ := h1 (hsub (mem_inter.2 ⟨hu ▸ mem_union_right _ hz, hzZ⟩))
          exact disjoint_left.1 hd this hz
        have hL₁Z : (L₁ ∩ Z).Nonempty := by
          obtain ⟨z, hz⟩ := hLZ
          exact ⟨z, mem_inter.2 ⟨h1 (hsub hz), (mem_inter.1 hz).2⟩⟩
        exact path_case hO hw hRS hL hL₁ hL₂ hd hu hL₂Z hL₁Z hpath (ih₁ (Or.inl hL₁Z))
      · -- the marked leaves lie in `L₂`
        have hL₁Z : Disjoint L₁ Z := by
          rw [disjoint_left]
          intro z hz hzZ
          have : z ∈ L₂ := h1 (hsub (mem_inter.2 ⟨hu ▸ mem_union_left _ hz, hzZ⟩))
          exact disjoint_left.1 hd hz this
        have hL₂Z : (L₂ ∩ Z).Nonempty := by
          obtain ⟨z, hz⟩ := hLZ
          exact ⟨z, mem_inter.2 ⟨h1 (hsub hz), (mem_inter.1 hz).2⟩⟩
        have hu' : L₂ ∪ L₁ = L := by rw [union_comm]; exact hu
        exact path_case hO hw hRS hL hL₂ hL₁ hd.symm hu' hL₁Z hL₂Z hpath (ih₂ (Or.inl hL₂Z))

end Rebuild

/-! ## Counting record changes on the paths -/

section Final

variable {k : ℕ} {A : Finset V} {O : Finset (Finset V)} {Z : Finset V}

variable (O Z) in
/-- The lower edges of the path nodes: clusters meeting `Z` whose parent is a path node. -/
def pathEdges : Finset (Finset V) :=
  O.filter fun D => D ≠ univ ∧ (D ∩ Z).Nonempty ∧ IsPathNode O Z (IsHier.par O D)

/-- The marked leaves below a path node lie in one child. -/
lemma pathNode_child (_hO : IsHier univ O) {P : Finset V} (_hP : P ∈ O) (hpath : IsPathNode O Z P) :
    ∃ N ∈ O, N ⊂ P ∧ P ∩ Z ⊆ N := by
  have hnl : ¬ IsLca O Z P := fun h => hpath.2.2 (Or.inr h)
  unfold IsLca at hnl
  push Not at hnl
  exact hnl hpath.2.1

lemma pathEdges_sibling (hO : IsHier univ O) :
    ∀ c ∈ pathEdges O Z, ∀ e ∈ pathEdges O Z, ¬ e ⊆ IsHier.par O c \ c := by
  intro c hc e he hes
  obtain ⟨hcO, hcu, hcZ, hpath⟩ := mem_filter.1 hc
  obtain ⟨heO, -, heZ, -⟩ := mem_filter.1 he
  obtain ⟨hPO, hsib, hdis, hunion⟩ := hO.par_spec hcO hcu
  obtain ⟨N, hN, hNP, hPZ⟩ := pathNode_child hO hPO hpath
  rcases hO.subset_child hcO hsib hunion hN hNP with h1 | h1
  · -- all marked leaves below the parent lie in `c`
    obtain ⟨z, hz⟩ := heZ
    rw [mem_inter] at hz
    have hzP : z ∈ IsHier.par O c := (sdiff_subset (hes hz.1))
    have : z ∈ c := h1 (hPZ (mem_inter.2 ⟨hzP, hz.2⟩))
    exact disjoint_left.1 hdis this (hes hz.1)
  · obtain ⟨z, hz⟩ := hcZ
    rw [mem_inter] at hz
    have hzP : z ∈ IsHier.par O c := hunion ▸ mem_union_left _ hz.1
    have : z ∈ IsHier.par O c \ c := h1 (hPZ (mem_inter.2 ⟨hzP, hz.2⟩))
    exact (mem_sdiff.1 this).2 hz.1

lemma bottoms_pathEdges_marked (hO : IsHier univ O) :
    bottoms O (pathEdges O Z) ⊆ O.filter (IsMarked O Z) := by
  intro b hb
  obtain ⟨hbE, hbot⟩ := mem_filter.1 hb
  obtain ⟨hbO, hbu, hbZ, -⟩ := mem_filter.1 hbE
  refine mem_filter.2 ⟨hbO, ?_⟩
  by_contra hmk
  have hpath : IsPathNode O Z b := ⟨hbu, hbZ, hmk⟩
  obtain ⟨N, hN, hNb, hbZN⟩ := pathNode_child hO hbO hpath
  have hc : 1 < b.card := by
    have := card_lt_card hNb
    have := hO.card_pos hN
    omega
  obtain ⟨b₁, h1, b₂, h2, hd, hu⟩ := hO.binary b hbO hc
  have key : ∀ c ∈ O, ∀ c' ∈ O, Disjoint c c' → c ∪ c' = b → N ⊆ c → False := by
    intro c hc c' hc' hdc huc hNc
    have hcE : c ∈ pathEdges O Z := by
      refine mem_filter.2 ⟨hc, ?_, ?_, ?_⟩
      · intro h
        have := huc ▸ hO.ssubset_of_child_left hc' hdc
        exact this.2 (h ▸ subset_univ b)
      · obtain ⟨z, hz⟩ := hbZ
        exact ⟨z, mem_inter.2 ⟨hNc (hbZN hz), (mem_inter.1 hz).2⟩⟩
      · rw [hO.par_child hbO hc hc' hdc huc]; exact hpath
    exact hbot c hcE (hO.par_child hbO hc hc' hdc huc)
  rcases hO.subset_child h1 h2 hu hN hNb with h | h
  · exact key b₁ h1 b₂ h2 hd hu h
  · exact key b₂ h2 b₁ h1 hd.symm (by rw [union_comm]; exact hu) h

lemma pnCount_le (_hO : IsHier univ O) :
    pnCount G A O Z univ ≤ ((pathEdges O Z).filter fun D =>
      (recF G A D, recD G A D) ≠ (recF G A (IsHier.par O D), recD G A (IsHier.par O D))).card := by
  unfold pnCount
  rw [← card_filter]
  refine card_le_card_of_forall_subsingleton (fun M D => IsHier.par O D = M) ?_ ?_
  · intro M hM
    obtain ⟨-, hpn⟩ := mem_filter.1 hM
    obtain ⟨hpath, D, hD, hpD, hDZ, hDu, hrc⟩ := hpn
    refine ⟨D, mem_filter.2 ⟨mem_filter.2 ⟨hD, hDu, hDZ, hpD ▸ hpath⟩, hpD ▸ hrc⟩, hpD⟩
  · intro D _ M₁ hM₁ M₂ hM₂
    simp only [Set.mem_ofPred_eq] at hM₁ hM₂
    rw [← hM₁.2, ← hM₂.2]

end Final

/-! ## Lemma 4.1 and Corollary 4.2 -/

lemma Layout.le_width (G : SimpleGraph V) [DecidableRel G.Adj] (U : Layout V) {L : Finset V}
    (hL : L ∈ U.clusters) : outCompl G L ≤ U.width G :=
  le_sup (f := outCompl G) hL

lemma compatible_side {X Y : Finset V} (h : Compatible X Y) :
    ∃ C, (C = Y ∨ C = Yᶜ) ∧ (C ⊆ X ∨ C ⊆ Xᶜ) := by
  rcases h with h | h | h | h
  · refine ⟨Y, Or.inl rfl, Or.inr fun y hy => mem_compl.2 fun hyX => ?_⟩
    have : y ∈ X ∩ Y := mem_inter.2 ⟨hyX, hy⟩
    rw [h] at this; exact notMem_empty y this
  · refine ⟨Yᶜ, Or.inr rfl, Or.inr fun y hy => mem_compl.2 fun hyX => ?_⟩
    have : y ∈ X ∩ Yᶜ := mem_inter.2 ⟨hyX, hy⟩
    rw [h] at this; exact notMem_empty y this
  · refine ⟨Y, Or.inl rfl, Or.inl fun y hy => ?_⟩
    by_contra hyX
    have : y ∈ Xᶜ ∩ Y := mem_inter.2 ⟨mem_compl.2 hyX, hy⟩
    rw [h] at this; exact notMem_empty y this
  · refine ⟨Yᶜ, Or.inr rfl, Or.inl fun y hy => ?_⟩
    by_contra hyX
    have : y ∈ Xᶜ ∩ Yᶜ := mem_inter.2 ⟨mem_compl.2 hyX, hy⟩
    rw [h] at this; exact notMem_empty y this

/-- **Lemma 4.1.** -/
theorem stage_one {k r : ℕ} (O : Layout V) (hO : O.width G ≤ k) (X : Finset V)
    (hX : cutRank G X ≤ r) :
    ∃ O' : Layout V, O'.width G ≤ k ∧ hcount O'.clusters X ≤ h0 k r ∧
      ∀ Y, Compatible X Y → hcount O'.clusters Y ≤ hcount O.clusters Y := by
  have hw : ∀ L ∈ O.clusters, outCompl G L ≤ k := fun L hL => (O.le_width G hL).trans hO
  by_cases hX0 : X.Nonempty ∧ Xᶜ.Nonempty
  · obtain ⟨Z, hZcard, hRS⟩ := exists_basis_leaves (G := G) X
    obtain ⟨H', ⟨hH', hH'w, hH'c⟩, hbound⟩ :=
      rebuild (A := X) (Z := Z) O.isHier hw hRS univ O.isHier.top_mem (Or.inr rfl)
    have hfilt : O.clusters.filter (· ⊆ (univ : Finset V)) = O.clusters :=
      filter_true_of_mem fun L _ => subset_univ L
    refine ⟨⟨H', hH'⟩, Finset.sup_le hH'w, ?_, ?_⟩
    · -- the count
      have hnp : ¬ (IsPathNode O.clusters Z univ ∧ Mixed X univ) := fun h => h.1.1 rfl
      rw [ite_eq_right hnp, add_zero] at hbound
      have hm := markCount_univ_le (Z := Z) O.isHier
      have hpn := pnCount_le (G := G) (A := X) (Z := Z) O.isHier
      obtain ⟨-, hagg⟩ := aggregate (G := G) O.isHier hw X
        (F := pathEdges O.clusters Z) (filter_subset _ _)
        (fun hu => (mem_filter.1 hu).2.1 rfl) (pathEdges_sibling O.isHier)
      have hbot : (bottoms O.clusters (pathEdges O.clusters Z)).card ≤ markCount O.clusters Z univ := by
        refine (card_le_card (bottoms_pathEdges_marked O.isHier)).trans ?_
        unfold markCount
        rw [hfilt, card_filter]
      unfold recordBound at hagg
      have hrb : k * ((bottoms O.clusters (pathEdges O.clusters Z)).card + 2 * cutRank G X) ≤
          k * (markCount O.clusters Z univ + 2 * cutRank G X) :=
        Nat.mul_le_mul_left k (by omega)
      have hmr : markCount O.clusters Z univ ≤ 4 * r + 1 := by omega
      have h1 : k * (markCount O.clusters Z univ + 2 * cutRank G X) ≤ k * (10 * r + 4) :=
        Nat.mul_le_mul_left k (by omega)
      show hcount H' X ≤ h0 k r
      unfold h0
      omega
    · intro Y hY
      obtain ⟨C, hCY, hCX⟩ := compatible_side hY
      have := hH'c C hCX
      rw [hfilt] at this
      rcases hCY with rfl | rfl
      · exact this
      · simp only [hcount_compl] at this
        exact this
  · refine ⟨O, hO, ?_, fun Y _ => le_rfl⟩
    rw [hcount_eq_zero_of_forall]
    · exact Nat.zero_le _
    · intro L _ hm
      apply hX0
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hm
      exact ⟨⟨x, (mem_inter.1 hx).2⟩, ⟨y, mem_compl.2 (mem_sdiff.1 hy).2⟩⟩

/-- Clusters of a layout are pairwise compatible. -/
lemma Layout.compatible (T : Layout V) {X Y : Finset V} (hX : X ∈ T.clusters)
    (hY : Y ∈ T.clusters) : Compatible X Y := by
  rcases T.isHier.laminar X hX Y hY with h | h | h
  · right; left
    rw [← disjoint_iff_inter_eq_empty]
    exact disjoint_of_subset_left h disjoint_compl_right
  · right; right; left
    rw [← disjoint_iff_inter_eq_empty]
    exact disjoint_of_subset_right h disjoint_compl_left
  · left
    exact disjoint_iff_inter_eq_empty.1 h

/-- **Corollary 4.2.** -/
theorem all_minima {k r : ℕ} (T O : Layout V) (hO : O.width G ≤ k)
    (hT : ∀ X ∈ T.clusters, cutRank G X ≤ r) :
    ∃ O₁ : Layout V, O₁.width G ≤ k ∧ ∀ X ∈ T.clusters, hcount O₁.clusters X ≤ h0 k r := by
  suffices key : ∀ s ⊆ T.clusters, ∃ O₁ : Layout V, O₁.width G ≤ k ∧
      ∀ X ∈ s, hcount O₁.clusters X ≤ h0 k r from key _ subset_rfl
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨O, hO, fun X hX => absurd hX (notMem_empty X)⟩
  | insert X s hXs ih =>
    intro hsub
    obtain ⟨O₁, hO₁, h₁⟩ := ih ((subset_insert X s).trans hsub)
    have hXT : X ∈ T.clusters := hsub (mem_insert_self X s)
    obtain ⟨O₂, hO₂, h₂X, h₂Y⟩ := stage_one (G := G) O₁ hO₁ X (hT X hXT)
    refine ⟨O₂, hO₂, fun Y hY => ?_⟩
    rcases mem_insert.1 hY with rfl | hY
    · exact h₂X
    · exact (h₂Y Y (T.compatible hXT (hsub (mem_insert_of_mem hY)))).trans (h₁ Y hY)

end CwApprox
