import CwApprox.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 2.3 and Section 3: matrices over `𝔽₂` and records

* Lemma 2.2 (`rank_le_card_rows`, `card_rows_le_two_pow_rank`)
* Lemma 2.3 (`kerRes` lemmas)
* the record functions `f` (`recF`) and `d` (`recD`), and inequality (1) (`recF_superadd`)
* Lemma 3.1 (`Rect.*`)
* Corollary 3.2 (`serialize`)
-/

open Finset Module

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Lemma 2.2 -/

section Lemma22

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Lemma 2.2, lower bound: the rank is at most the number of distinct rows. -/
theorem rank_le_card_rows (M : Matrix m n (ZMod 2)) :
    M.rank ≤ (univ.image M.row).card := by
  classical
  rw [← Matrix.finrank_span_range_row]
  have : Set.range M.row = ((univ.image M.row : Finset (n → ZMod 2)) : Set (n → ZMod 2)) := by
    ext v; simp
  rw [this]
  exact finrank_span_finset_le_card _

omit [DecidableEq n] in
/-- Lemma 2.2, upper bound: the number of distinct rows is at most `2 ^ rank`. -/
theorem card_rows_le_two_pow_rank (M : Matrix m n (ZMod 2)) :
    (univ.image M.row).card ≤ 2 ^ M.rank := by
  classical
  rw [← Matrix.finrank_span_range_row]
  set W := Submodule.span (ZMod 2) (Set.range M.row)
  have hcard : Nat.card W = 2 ^ finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod]
  calc (univ.image M.row).card
      = ((univ.image M.row : Finset (n → ZMod 2)) : Set (n → ZMod 2)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ (W : Set (n → ZMod 2)).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        intro v hv
        simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hv
        obtain ⟨i, rfl⟩ := hv
        exact Submodule.subset_span ⟨i, rfl⟩
    _ = Nat.card W := (Nat.card_coe_set_eq _).symm
    _ = 2 ^ finrank (ZMod 2) W := hcard

end Lemma22

/-! ## Lemma 2.3: kernels of coordinate restrictions -/

section Lemma23

/-- Vectors vanishing outside `S`. -/
def vanishOutside (S : Finset V) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {z | ∀ v, v ∉ S → z v = 0}
  add_mem' {a b} ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' v _ := rfl
  smul_mem' c z hz v hv := by simp [hz v hv]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma mem_vanishOutside {S : Finset V} {z : V → ZMod 2} :
    z ∈ vanishOutside S ↔ ∀ v, v ∉ S → z v = 0 := Iff.rfl

omit [Fintype V] [DecidableEq V] in
lemma vanishOutside_mono {S T : Finset V} (h : S ⊆ T) : vanishOutside S ≤ vanishOutside T :=
  fun _ hz v hv => hz v (fun hvS => hv (h hvS))

/-- `ker res_D` for a subspace `W`: vectors of `W` vanishing on `D`. -/
def kerRes (W : Submodule (ZMod 2) (V → ZMod 2)) (D : Finset V) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  W ⊓ vanishOutside Dᶜ

/-- Lemma 2.3 (first statement): two vectors have the same nonzero coordinates in `D` iff their
difference lies in `ker res_D`. -/
theorem kerRes_sub_iff (W : Submodule (ZMod 2) (V → ZMod 2)) (D : Finset V) {u v : V → ZMod 2}
    (hu : u ∈ W) (hv : v ∈ W) :
    (∀ c ∈ D, (u c ≠ 0 ↔ v c ≠ 0)) ↔ u - v ∈ kerRes W D := by
  have key : ∀ a b : ZMod 2, ((a ≠ 0 ↔ b ≠ 0) ↔ a - b = 0) := by decide
  simp only [kerRes, Submodule.mem_inf, mem_vanishOutside, mem_compl, not_not, Pi.sub_apply]
  constructor
  · intro h
    exact ⟨W.sub_mem hu hv, fun c hc => (key _ _).1 (h c hc)⟩
  · rintro ⟨-, h⟩ c hc
    exact (key _ _).2 (h c hc)

/-- Lemma 2.3 (second statement): monotonicity. -/
theorem kerRes_anti (W : Submodule (ZMod 2) (V → ZMod 2)) {D E : Finset V} (h : D ⊆ E) :
    kerRes W E ≤ kerRes W D :=
  inf_le_inf_left _ (vanishOutside_mono (compl_subset_compl.2 h))

/-- Lemma 2.3 (second statement): equality when the dimensions agree. -/
theorem kerRes_eq_of_finrank (W : Submodule (ZMod 2) (V → ZMod 2)) {D E : Finset V} (h : D ⊆ E)
    (hd : finrank (ZMod 2) (kerRes W E) = finrank (ZMod 2) (kerRes W D)) :
    kerRes W E = kerRes W D :=
  Submodule.eq_of_le_of_finrank_eq (kerRes_anti W h) hd

/-- Vectors supported on `S` and on a disjoint `T` intersect trivially; their sum is supported on
`S ∪ T`.  This is the key to the last statement of Lemma 2.3. -/
theorem finrank_add_le_of_disjoint (W : Submodule (ZMod 2) (V → ZMod 2)) {S T : Finset V}
    (h : Disjoint S T) :
    finrank (ZMod 2) ↥(W ⊓ vanishOutside S) + finrank (ZMod 2) ↥(W ⊓ vanishOutside T) ≤
      finrank (ZMod 2) ↥(W ⊓ vanishOutside (S ∪ T)) := by
  have hinf : (W ⊓ vanishOutside S) ⊓ (W ⊓ vanishOutside T) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨-, hS⟩, ⟨-, hT⟩⟩
    rw [Submodule.mem_bot]
    funext v
    by_cases hv : v ∈ S
    · exact hT v (disjoint_left.1 h hv)
    · exact hS v hv
  have hsup : (W ⊓ vanishOutside S) ⊔ (W ⊓ vanishOutside T) ≤ W ⊓ vanishOutside (S ∪ T) :=
    sup_le (inf_le_inf_left _ (vanishOutside_mono subset_union_left))
      (inf_le_inf_left _ (vanishOutside_mono subset_union_right))
  have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ vanishOutside S) (W ⊓ vanishOutside T)
  rw [hinf, finrank_bot, add_zero] at this
  rw [← this]
  exact Submodule.finrank_mono hsup

/-- Lemma 2.3 (third statement), in the paper's form. -/
theorem kerRes_disjoint (W : Submodule (ZMod 2) (V → ZMod 2)) {X Y : Finset V}
    (h : Disjoint X Y) :
    finrank (ZMod 2) ↥(kerRes W Xᶜ) + finrank (ZMod 2) ↥(kerRes W Yᶜ) ≤
      finrank (ZMod 2) ↥(kerRes W (X ∪ Y)ᶜ) := by
  have e : ∀ Z : Finset V, kerRes W Zᶜ = W ⊓ vanishOutside Z := fun Z => by
    simp only [kerRes, compl_compl]
  rw [e, e, e]
  exact finrank_add_le_of_disjoint W h

end Lemma23

/-! ## Record functions -/

section Records

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The indicator vector of `N_G(y) ∩ C`. -/
def nbVec (C : Finset V) (y : V) : V → ZMod 2 :=
  fun v => if v ∈ C ∧ G.Adj y v then 1 else 0

/-- The span of the vectors of `N_G(y) ∩ C` for `y ∉ C`.  For a cut `(A, B)` with cut matrix `M`,
`oddSpace G A` is the column space of `M` and `oddSpace G B` is its row space (as vectors on `V`
supported on the respective side).  Its elements are the indicator vectors of the odd
neighborhoods `Odd_C(Y)` for `Y ⊆ V \ C`. -/
noncomputable def oddSpace (C : Finset V) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) (nbVec G C '' (↑Cᶜ : Set V))

/-- `K_C(S)`: the odd neighborhoods on side `C` that lie in `S`. -/
noncomputable def Kspace (C S : Finset V) : Submodule (ZMod 2) (V → ZMod 2) :=
  oddSpace G C ⊓ vanishOutside S

/-- The first record function `f(S) = dim K_A(S) + dim K_B(S)` for the cut `(A, Aᶜ)`. -/
noncomputable def recF (A S : Finset V) : ℕ :=
  finrank (ZMod 2) (Kspace G A S) + finrank (ZMod 2) (Kspace G Aᶜ S)

/-- The second record function `d(S)`: the number of `S`-external neighborhoods that have a
witness in `S ∩ A` and a witness in `S ∩ B`. -/
def recD (A S : Finset V) : ℕ :=
  ((S ∩ A).image (extNbhd G S) ∩ (S ∩ Aᶜ).image (extNbhd G S)).card

variable {G}

omit [Fintype V] in
lemma nbVec_vanish {C : Finset V} {y v : V} (hv : v ∉ C) : nbVec G C y v = 0 := by
  simp [nbVec, hv]

lemma oddSpace_le (C : Finset V) : oddSpace G C ≤ vanishOutside C := by
  rw [oddSpace, Submodule.span_le]
  rintro _ ⟨y, -, rfl⟩ v hv
  exact nbVec_vanish hv

lemma nbVec_mem {C : Finset V} {y : V} (hy : y ∉ C) : nbVec G C y ∈ oddSpace G C :=
  Submodule.subset_span ⟨y, by simpa using hy, rfl⟩

lemma Kspace_mono (C : Finset V) {S T : Finset V} (h : S ⊆ T) : Kspace G C S ≤ Kspace G C T :=
  inf_le_inf_left _ (vanishOutside_mono h)

lemma Kspace_univ (C : Finset V) : Kspace G C univ = oddSpace G C := by
  rw [Kspace, inf_eq_left]
  intro z _ v hv
  exact absurd (mem_univ v) hv

lemma finrank_Kspace_mono (C : Finset V) {S T : Finset V} (h : S ⊆ T) :
    finrank (ZMod 2) (Kspace G C S) ≤ finrank (ZMod 2) (Kspace G C T) :=
  Submodule.finrank_mono (Kspace_mono C h)

/-- `f` is nondecreasing. -/
lemma recF_mono (A : Finset V) {S T : Finset V} (h : S ⊆ T) : recF G A S ≤ recF G A T :=
  add_le_add (finrank_Kspace_mono A h) (finrank_Kspace_mono Aᶜ h)

lemma recF_empty (A : Finset V) : recF G A ∅ = 0 := by
  have : ∀ C : Finset V, Kspace G C ∅ = ⊥ := by
    intro C
    rw [eq_bot_iff]
    rintro z ⟨-, hz⟩
    rw [Submodule.mem_bot]
    funext v
    exact hz v (notMem_empty v)
  simp [recF, this]

lemma Kspace_superadd (C : Finset V) {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) :
    finrank (ZMod 2) (Kspace G C S₁) + finrank (ZMod 2) (Kspace G C S₂) ≤
      finrank (ZMod 2) (Kspace G C (S₁ ∪ S₂)) :=
  finrank_add_le_of_disjoint (oddSpace G C) h

/-- Inequality (1): `f(S₁) + f(S₂) ≤ f(S₁ ∪ S₂)` for disjoint `S₁, S₂`. -/
theorem recF_superadd (A : Finset V) {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) :
    recF G A S₁ + recF G A S₂ ≤ recF G A (S₁ ∪ S₂) := by
  have h1 := Kspace_superadd (G := G) A h
  have h2 := Kspace_superadd (G := G) Aᶜ h
  unfold recF
  omega

/-! ### `f(V) = 2s` -/

/-- Extension by zero from functions on `A` to functions on `V`. -/
noncomputable def extOn (P : V → Prop) [DecidablePred P] :
    ({v // P v} → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun w v := if h : P v then w ⟨v, h⟩ else 0
  map_add' w w' := by funext v; by_cases h : P v <;> simp [h]
  map_smul' c w := by funext v; by_cases h : P v <;> simp [h]

omit [Fintype V] [DecidableEq V] in
lemma extOn_injective (P : V → Prop) [DecidablePred P] : Function.Injective (extOn P) := by
  intro w w' h
  funext ⟨v, hv⟩
  have := congrFun h v
  simpa [extOn, hv] using this

omit [Fintype V] [DecidableEq V] in
lemma finrank_map_extOn (P : V → Prop) [DecidablePred P] (p : Submodule (ZMod 2) ({v // P v} → ZMod 2)) :
    finrank (ZMod 2) (p.map (extOn P)) = finrank (ZMod 2) p :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (extOn_injective P) p)).symm

variable (G) in
/-- The column space of the cut matrix has dimension the cut rank. -/
theorem finrank_oddSpace (A : Finset V) : finrank (ZMod 2) (oddSpace G A) = cutRank G A := by
  have hset : nbVec G A '' (↑Aᶜ : Set V) =
      (extOn (fun v => v ∈ A)) '' Set.range (cutMatrix G A).col := by
    ext z
    simp only [Set.mem_image, Set.mem_range, coe_compl, Set.mem_compl_iff, mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      funext v
      by_cases hv : v ∈ A
      · simp [extOn, nbVec, hv, Matrix.col, Matrix.transpose, cutMatrix, G.adj_comm,
          ]
      · simp [extOn, nbVec, hv]
    · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      funext v
      by_cases hv : v ∈ A
      · simp [extOn, nbVec, hv, Matrix.col, Matrix.transpose, cutMatrix, G.adj_comm,
          ]
      · simp [extOn, nbVec, hv]
  rw [cutRank, ← Matrix.finrank_span_range_col, ← finrank_map_extOn (fun v => v ∈ A),
    Submodule.map_span, oddSpace, hset]

variable (G) in
/-- The row space of the cut matrix has dimension the cut rank. -/
theorem finrank_oddSpace_compl (A : Finset V) :
    finrank (ZMod 2) (oddSpace G Aᶜ) = cutRank G A := by
  have hset : nbVec G Aᶜ '' (↑Aᶜᶜ : Set V) =
      (extOn (fun v => v ∉ A)) '' Set.range (cutMatrix G A).row := by
    ext z
    simp only [Set.mem_image, Set.mem_range, mem_coe, compl_compl,
      ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      funext v
      by_cases hv : v ∈ A
      · simp [extOn, nbVec, hv]
      · simp [extOn, nbVec, hv, Matrix.row, cutMatrix]
    · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      funext v
      by_cases hv : v ∈ A
      · simp [extOn, nbVec, hv]
      · simp [extOn, nbVec, hv, Matrix.row, cutMatrix]
  rw [cutRank, ← Matrix.finrank_span_range_row, ← finrank_map_extOn (fun v => v ∉ A),
    Submodule.map_span, oddSpace, hset]

variable (G) in
/-- `f(V) = 2s`, where `s` is the cut rank of `A`. -/
theorem recF_univ (A : Finset V) : recF G A univ = 2 * cutRank G A := by
  rw [recF, Kspace_univ, Kspace_univ, finrank_oddSpace, finrank_oddSpace_compl]
  ring

/-! ### The identity `q(S) + d(S) = |…(S ∩ A)| + |…(S ∩ B)|` -/

variable (G) in
lemma outCompl_add_recD (A S : Finset V) :
    outCompl G S + recD G A S =
      ((S ∩ A).image (extNbhd G S)).card + ((S ∩ Aᶜ).image (extNbhd G S)).card := by
  have h1 : S.image (extNbhd G S) =
      (S ∩ A).image (extNbhd G S) ∪ (S ∩ Aᶜ).image (extNbhd G S) := by
    rw [← image_union]
    congr 1
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  rw [outCompl, recD, h1]
  exact card_union_add_card_inter _ _

/-- `0 ≤ d(S) ≤ q(S)`. -/
lemma recD_le_outCompl (A S : Finset V) : recD G A S ≤ outCompl G S := by
  rw [recD, outCompl]
  exact card_le_card (inter_subset_left.trans (image_subset_image inter_subset_left))

/-! ### Lemma 3.1 -/

/-- Two vertices on the same side `C` have the same `T`-external neighborhood iff they agree
on `C \ T` and the difference of their neighborhood vectors on the other side lies in
`K_{Cᶜ}(T)`. -/
lemma extNbhd_eq_iff_K {C T : Finset V} {x x' : V} (hx : x ∈ C) (hx' : x' ∈ C) :
    extNbhd G T x = extNbhd G T x' ↔
      (∀ z ∈ C, z ∉ T → (G.Adj x z ↔ G.Adj x' z)) ∧
        nbVec G Cᶜ x + nbVec G Cᶜ x' ∈ Kspace G Cᶜ T := by
  have hmem : nbVec G Cᶜ x + nbVec G Cᶜ x' ∈ oddSpace G Cᶜ :=
    (oddSpace G Cᶜ).add_mem (nbVec_mem (by simpa using hx)) (nbVec_mem (by simpa using hx'))
  have key : ∀ p q : Prop, [Decidable p] → [Decidable q] →
      (((if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) = 0) ↔ (p ↔ q)) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide
  rw [extNbhd_eq_iff, Kspace, Submodule.mem_inf, mem_vanishOutside]
  simp only [hmem, true_and]
  constructor
  · intro h
    refine ⟨fun z _ hz => h z hz, fun v hv => ?_⟩
    by_cases hvC : v ∈ C
    · simp [nbVec, hvC]
    · simp only [Pi.add_apply, nbVec, mem_compl, hvC, not_false_eq_true, true_and]
      exact (key _ _).2 (h v hv)
  · rintro ⟨h1, h2⟩ z hz
    by_cases hzC : z ∈ C
    · exact h1 z hzC hz
    · have := h2 z hz
      simp only [Pi.add_apply, nbVec, mem_compl, hzC, not_false_eq_true, true_and] at this
      exact (key _ _).1 this

lemma card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ x' ∈ s, g x = g x' → f x = f x') :
    (s.image f).card ≤ (s.image g).card := by
  classical
  calc (s.image f).card = ((s.image fun x => (f x, g x)).image Prod.fst).card := by
        rw [image_image]; rfl
    _ ≤ (s.image fun x => (f x, g x)).card := card_image_le
    _ = ((s.image fun x => (f x, g x)).image Prod.snd).card := by
        symm
        refine card_image_of_injOn ?_
        rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' he
        simp only [coe_image, Set.mem_image, mem_coe, Prod.mk.injEq] at hab hab'
        obtain ⟨x, hx, rfl, rfl⟩ := hab
        obtain ⟨x', hx', rfl, rfl⟩ := hab'
        simp only at he
        simp [he, h x hx x' hx' he]
    _ = (s.image g).card := by rw [image_image]; rfl

/-- If the images of `f` and `g` on `s` have the same fibres, they have the same size. -/
lemma card_image_eq_of_fibres {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ x' ∈ s, (f x = f x' ↔ g x = g x')) :
    (s.image f).card = (s.image g).card :=
  le_antisymm (card_image_le_of_factor s f g fun x hx x' hx' => (h x hx x' hx').2)
    (card_image_le_of_factor s g f fun x hx x' hx' => (h x hx x' hx').1)

variable (G) in
/-- `r_A(i)`: the number of classes of `A_i` (computed at `S_{i0}`). -/
def rA (As Bs : ℕ → Finset V) (i : ℕ) : ℕ := ((As i).image (extNbhd G (As i ∪ Bs 0))).card

variable (G) in
/-- `r_B(j)`: the number of classes of `B_j` (computed at `S_{0j}`). -/
def rB (As Bs : ℕ → Finset V) (j : ℕ) : ℕ := ((Bs j).image (extNbhd G (As 0 ∪ Bs j))).card

/-- The hypotheses of Lemma 3.1: two chains `A₀ ⊆ ⋯ ⊆ A_a ⊆ A` and `B₀ ⊆ ⋯ ⊆ B_b ⊆ B = Aᶜ` such
that `f(S₀₀) = f(S_{ab})`, where `S_{ij} = A_i ∪ B_j`. -/
structure Rect (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (As Bs : ℕ → Finset V)
    (a b : ℕ) : Prop where
  subA : ∀ i, As i ⊆ A
  subB : ∀ j, Bs j ⊆ Aᶜ
  monoA : ∀ i i', i ≤ i' → i' ≤ a → As i ⊆ As i'
  monoB : ∀ j j', j ≤ j' → j' ≤ b → Bs j ⊆ Bs j'
  hf : recF G A (As 0 ∪ Bs 0) = recF G A (As a ∪ Bs b)

namespace Rect

variable {A : Finset V} {As Bs : ℕ → Finset V} {a b : ℕ} (R : Rect G A As Bs a b)
include R

lemma inter_A {i j : ℕ} : (As i ∪ Bs j) ∩ A = As i := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxA⟩
    · exact hx
    · exact absurd hxA (mem_compl.1 (R.subB j hx))
  · intro hx
    exact ⟨Or.inl hx, R.subA i hx⟩

lemma inter_B {i j : ℕ} : (As i ∪ Bs j) ∩ Aᶜ = Bs j := by
  ext x
  simp only [mem_inter, mem_union, mem_compl]
  constructor
  · rintro ⟨hx | hx, hxA⟩
    · exact absurd (R.subA i hx) hxA
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, mem_compl.1 (R.subB j hx)⟩

lemma S_mono {i i' j j' : ℕ} (hi : i ≤ i') (hi' : i' ≤ a) (hj : j ≤ j') (hj' : j' ≤ b) :
    As i ∪ Bs j ⊆ As i' ∪ Bs j' :=
  union_subset_union (R.monoA i i' hi hi') (R.monoB j j' hj hj')

/-- All the spaces `K_A(S_{ij})` coincide, and so do all `K_B(S_{ij})`. -/
lemma K_eq {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    Kspace G A (As i ∪ Bs j) = Kspace G A (As 0 ∪ Bs 0) ∧
      Kspace G Aᶜ (As i ∪ Bs j) = Kspace G Aᶜ (As 0 ∪ Bs 0) := by
  have h0 := R.S_mono (Nat.zero_le i) hi (Nat.zero_le j) hj
  have h1 := R.S_mono hi le_rfl hj le_rfl
  have h01 := h0.trans h1
  have a1 := finrank_Kspace_mono (G := G) A h01
  have b1 := finrank_Kspace_mono (G := G) Aᶜ h01
  have hf := R.hf
  unfold recF at hf
  have ea : finrank (ZMod 2) (Kspace G A (As 0 ∪ Bs 0)) =
      finrank (ZMod 2) (Kspace G A (As a ∪ Bs b)) := by omega
  have eb : finrank (ZMod 2) (Kspace G Aᶜ (As 0 ∪ Bs 0)) =
      finrank (ZMod 2) (Kspace G Aᶜ (As a ∪ Bs b)) := by omega
  have EA := Submodule.eq_of_le_of_finrank_eq (Kspace_mono A h01) ea
  have EB := Submodule.eq_of_le_of_finrank_eq (Kspace_mono Aᶜ h01) eb
  constructor
  · apply le_antisymm
    · rw [EA]; exact Kspace_mono A h1
    · exact Kspace_mono A h0
  · apply le_antisymm
    · rw [EB]; exact Kspace_mono Aᶜ h1
    · exact Kspace_mono Aᶜ h0

/-- Lemma 3.1(1), side `A`: the partition of `A_i` by `S_{ij}`-external neighborhoods does not
depend on `j`. -/
theorem partA {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) {x x' : V} (hx : x ∈ As i)
    (hx' : x' ∈ As i) :
    extNbhd G (As i ∪ Bs j) x = extNbhd G (As i ∪ Bs j) x' ↔
      extNbhd G (As i ∪ Bs 0) x = extNbhd G (As i ∪ Bs 0) x' := by
  rw [extNbhd_eq_iff_K (R.subA i hx) (R.subA i hx'),
    extNbhd_eq_iff_K (R.subA i hx) (R.subA i hx'),
    (R.K_eq hi hj).2, (R.K_eq hi (Nat.zero_le b)).2]
  have : ∀ j, ∀ z ∈ A, (z ∉ As i ∪ Bs j ↔ z ∉ As i) := by
    intro j z hz
    rw [← R.inter_A (i := i) (j := j)]
    simp [hz]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz hzS => h1 z hz ((this j z hz).2 ((this 0 z hz).1 hzS)), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz hzS => h1 z hz ((this 0 z hz).2 ((this j z hz).1 hzS)), h2⟩

/-- Lemma 3.1(1), side `B`. -/
theorem partB {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) {y y' : V} (hy : y ∈ Bs j)
    (hy' : y' ∈ Bs j) :
    extNbhd G (As i ∪ Bs j) y = extNbhd G (As i ∪ Bs j) y' ↔
      extNbhd G (As 0 ∪ Bs j) y = extNbhd G (As 0 ∪ Bs j) y' := by
  rw [extNbhd_eq_iff_K (R.subB j hy) (R.subB j hy'),
    extNbhd_eq_iff_K (R.subB j hy) (R.subB j hy'), compl_compl,
    (R.K_eq hi hj).1, (R.K_eq (Nat.zero_le a) hj).1]
  have : ∀ i, ∀ z ∈ Aᶜ, (z ∉ As i ∪ Bs j ↔ z ∉ Bs j) := by
    intro i z hz
    rw [← R.inter_B (i := i) (j := j)]
    simp [hz]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz hzS => h1 z hz ((this i z hz).2 ((this 0 z hz).1 hzS)), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz hzS => h1 z hz ((this 0 z hz).2 ((this i z hz).1 hzS)), h2⟩

/-- Lemma 3.1(1): the number `r_A(i)` of classes of `A_i` does not depend on `j`. -/
theorem card_classes_A {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    ((As i).image (extNbhd G (As i ∪ Bs j))).card = rA G As Bs i := by
  exact card_image_eq_of_fibres _ _ _ (fun x hx x' hx' => R.partA hi hj hx hx')

/-- Lemma 3.1(1): the number `r_B(j)` of classes of `B_j` does not depend on `i`. -/
theorem card_classes_B {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    ((Bs j).image (extNbhd G (As i ∪ Bs j))).card = rB G As Bs j := by
  exact card_image_eq_of_fibres _ _ _ (fun x hx x' hx' => R.partB hi hj hx hx')

/-- Lemma 3.1(2): `d(S_{ij})` is nondecreasing in `j`. -/
theorem d_mono_j {i j j' : ℕ} (hi : i ≤ a) (hjj' : j ≤ j') (hj' : j' ≤ b) :
    recD G A (As i ∪ Bs j) ≤ recD G A (As i ∪ Bs j') := by
  have hj : j ≤ b := hjj'.trans hj'
  have hSS : As i ∪ Bs j ⊆ As i ∪ Bs j' := R.S_mono le_rfl hi hjj' hj'
  unfold recD
  rw [R.inter_A, R.inter_B, R.inter_A, R.inter_B]
  refine card_le_card_of_injOn (fun Y => Y \ (As i ∪ Bs j')) ?_ ?_
  · intro Y hY
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_image] at hY ⊢
    obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyY⟩⟩ := hY
    refine ⟨⟨x, hx, extNbhd_mono_eq hSS x⟩, ⟨y, R.monoB j j' hjj' hj' hy, ?_⟩⟩
    rw [extNbhd_mono_eq hSS y, hyY]
  · intro Y₁ hY₁ Y₂ hY₂ he
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_image] at hY₁ hY₂
    obtain ⟨⟨x₁, hx₁, rfl⟩, -⟩ := hY₁
    obtain ⟨⟨x₂, hx₂, rfl⟩, -⟩ := hY₂
    simp only at he
    rw [← extNbhd_mono_eq hSS, ← extNbhd_mono_eq hSS] at he
    exact (R.partA hi hj hx₁ hx₂).2 ((R.partA hi hj' hx₁ hx₂).1 he)

/-- Lemma 3.1(2): `d(S_{ij})` is nondecreasing in `i`. -/
theorem d_mono_i {i i' j : ℕ} (hii' : i ≤ i') (hi' : i' ≤ a) (hj : j ≤ b) :
    recD G A (As i ∪ Bs j) ≤ recD G A (As i' ∪ Bs j) := by
  have hi : i ≤ a := hii'.trans hi'
  have hSS : As i ∪ Bs j ⊆ As i' ∪ Bs j := R.S_mono hii' hi' le_rfl hj
  unfold recD
  rw [R.inter_A, R.inter_B, R.inter_A, R.inter_B]
  refine card_le_card_of_injOn (fun Y => Y \ (As i' ∪ Bs j)) ?_ ?_
  · intro Y hY
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_image] at hY ⊢
    obtain ⟨⟨x, hx, hxY⟩, ⟨y, hy, rfl⟩⟩ := hY
    refine ⟨⟨x, R.monoA i i' hii' hi' hx, ?_⟩, ⟨y, hy, extNbhd_mono_eq hSS y⟩⟩
    rw [extNbhd_mono_eq hSS x, hxY]
  · intro Y₁ hY₁ Y₂ hY₂ he
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_image] at hY₁ hY₂
    obtain ⟨-, ⟨y₁, hy₁, rfl⟩⟩ := hY₁
    obtain ⟨-, ⟨y₂, hy₂, rfl⟩⟩ := hY₂
    simp only at he
    rw [← extNbhd_mono_eq hSS, ← extNbhd_mono_eq hSS] at he
    exact (R.partB hi hj hy₁ hy₂).2 ((R.partB hi' hj hy₁ hy₂).1 he)

/-- Lemma 3.1(2): if moreover `d(S₀₀) = d(S_{ab})`, then `d` is constant and
`q(S_{ij}) = r_A(i) + r_B(j) - d`. -/
theorem additive (hd : recD G A (As 0 ∪ Bs 0) = recD G A (As a ∪ Bs b)) {i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) :
    recD G A (As i ∪ Bs j) = recD G A (As 0 ∪ Bs 0) ∧
      outCompl G (As i ∪ Bs j) + recD G A (As 0 ∪ Bs 0) = rA G As Bs i + rB G As Bs j := by
  have d1 : recD G A (As 0 ∪ Bs 0) ≤ recD G A (As i ∪ Bs j) :=
    (R.d_mono_i (Nat.zero_le i) hi (Nat.zero_le b)).trans (R.d_mono_j hi (Nat.zero_le j) hj)
  have d2 : recD G A (As i ∪ Bs j) ≤ recD G A (As a ∪ Bs b) :=
    (R.d_mono_i hi le_rfl hj).trans (R.d_mono_j le_rfl hj le_rfl)
  have heq : recD G A (As i ∪ Bs j) = recD G A (As 0 ∪ Bs 0) := by omega
  refine ⟨heq, ?_⟩
  have := outCompl_add_recD G A (As i ∪ Bs j)
  rw [R.inter_A, R.inter_B, heq, R.card_classes_A hi hj, R.card_classes_B hi hj] at this
  exact this

end Rect

/-! ### Corollary 3.2 -/

/-- Corollary 3.2. -/
theorem serialize (A D F : Finset V) {k : ℕ} (hD : outCompl G D ≤ k)
    (hDF : outCompl G (D ∪ F) ≤ k) (hf : recF G A D = recF G A (D ∪ F))
    (hd : recD G A D = recD G A (D ∪ F)) :
    outCompl G (D ∪ (F ∩ A)) ≤ k ∨ outCompl G (D ∪ (F ∩ Aᶜ)) ≤ k := by
  set As : ℕ → Finset V := fun i => if i = 0 then D ∩ A else (D ∪ F) ∩ A with hAs
  set Bs : ℕ → Finset V := fun j => if j = 0 then D ∩ Aᶜ else (D ∪ F) ∩ Aᶜ with hBs
  have e00 : As 0 ∪ Bs 0 = D := by
    simp only [hAs, hBs, ite_true]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have e11 : As 1 ∪ Bs 1 = D ∪ F := by
    simp only [hAs, hBs, one_ne_zero, ite_false]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have e10 : As 1 ∪ Bs 0 = D ∪ (F ∩ A) := by
    simp only [hAs, hBs, one_ne_zero, ite_false, ite_true]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have e01 : As 0 ∪ Bs 1 = D ∪ (F ∩ Aᶜ) := by
    simp only [hAs, hBs, one_ne_zero, ite_false, ite_true]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have R : Rect G A As Bs 1 1 := {
    subA := fun i => by simp only [hAs]; split_ifs <;> exact inter_subset_right
    subB := fun j => by simp only [hBs]; split_ifs <;> exact inter_subset_right
    monoA := fun i i' hii' hi' => by
      simp only [hAs]
      split_ifs <;> first
        | exact subset_rfl
        | exact inter_subset_inter_right subset_union_left
        | omega
    monoB := fun j j' hjj' hj' => by
      simp only [hBs]
      split_ifs <;> first
        | exact subset_rfl
        | exact inter_subset_inter_right subset_union_left
        | omega
    hf := by rw [e00, e11]; exact hf }
  have hd' : recD G A (As 0 ∪ Bs 0) = recD G A (As 1 ∪ Bs 1) := by rw [e00, e11]; exact hd
  have q00 := (R.additive hd' (Nat.zero_le 1) (Nat.zero_le 1)).2
  have q11 := (R.additive hd' le_rfl le_rfl).2
  have q10 := (R.additive hd' le_rfl (Nat.zero_le 1)).2
  have q01 := (R.additive hd' (Nat.zero_le 1) le_rfl).2
  simp only [e00, e11, e10, e01] at q00 q11 q10 q01
  by_contra hcon
  push Not at hcon
  omega

end Records

end CwApprox
