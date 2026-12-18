import CwApprox.Imports
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Basic notions

Formalization of the preliminaries (Section 2) of
*An FPT 2-approximation algorithm for clique-width* (O. Kwon).

Throughout, `V` is a finite type of vertices and `G : SimpleGraph V`.

## Layouts

A *layout* of `G` is a rooted full binary tree together with a bijection from its leaves to
`V(G)`.  Every node `t` of such a tree is determined by its *cluster* `L_U(t)` (the set of leaves
below `t`): distinct nodes of a rooted full binary tree have distinct clusters.  We therefore
represent a layout by its family of clusters, see `IsHier`: a laminar family of nonempty sets
that contains the ground set and all singletons, in which every non-singleton member is the
disjoint union of two members (its two children).  Edges of the tree correspond to the
non-root clusters (the edge from a cluster to its parent).
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Out complexity -/

section OutCompl
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `S`-external neighborhood `N_G(x) \ S` of a vertex `x`. -/
def extNbhd (S : Finset V) (x : V) : Finset V :=
  univ.filter fun z => G.Adj x z ∧ z ∉ S

/-- The `S`-out complexity `q_G(S) = |{N_G(x) \ S : x ∈ S}|`. -/
def outCompl (S : Finset V) : ℕ :=
  (S.image (extNbhd G S)).card

variable {G}

@[simp] lemma mem_extNbhd {S : Finset V} {x z : V} :
    z ∈ extNbhd G S x ↔ G.Adj x z ∧ z ∉ S := by
  simp [extNbhd]

lemma extNbhd_eq_iff {S : Finset V} {x y : V} :
    extNbhd G S x = extNbhd G S y ↔ ∀ z, z ∉ S → (G.Adj x z ↔ G.Adj y z) := by
  constructor
  · intro h z hz
    have := congrArg (z ∈ ·) h
    simpa [hz] using this
  · intro h
    ext z
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz, h z hz]

/-- External neighborhoods for a larger set are obtained by removing the larger set. -/
lemma extNbhd_mono_eq {S S' : Finset V} (h : S ⊆ S') (x : V) :
    extNbhd G S' x = extNbhd G S x \ S' := by
  ext z
  simp only [mem_extNbhd, mem_sdiff]
  constructor
  · rintro ⟨hxz, hz⟩
    exact ⟨⟨hxz, fun hzS => hz (h hzS)⟩, hz⟩
  · rintro ⟨⟨hxz, -⟩, hz⟩
    exact ⟨hxz, hz⟩

end OutCompl

/-! ## Cuts, cut matrices and cut rank -/

section CutRank
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cut matrix of the cut `(A, V \ A)`: rows indexed by `A`, columns by `V \ A`, with entry
`1` exactly for edges of `G`. -/
def cutMatrix (A : Finset V) : Matrix {a // a ∈ A} {b // b ∉ A} (ZMod 2) :=
  Matrix.of fun a b => if G.Adj a b then 1 else 0

/-- The cut rank of `A`: the rank over `𝔽₂` of its cut matrix. -/
noncomputable def cutRank (A : Finset V) : ℕ :=
  (cutMatrix G A).rank

end CutRank

/-- Two sets `X, Y ⊆ V` are *compatible* if one of the four intersections of a side of the cut
`(X, V \ X)` with a side of `(Y, V \ Y)` is empty. -/
def Compatible (X Y : Finset V) : Prop :=
  X ∩ Y = ∅ ∨ X ∩ Yᶜ = ∅ ∨ Xᶜ ∩ Y = ∅ ∨ Xᶜ ∩ Yᶜ = ∅

/-! ## Mixed sets -/

/-- A set `L` is `X`-mixed if it meets both `X` and `V \ X`. -/
def Mixed (X L : Finset V) : Prop :=
  (L ∩ X).Nonempty ∧ (L \ X).Nonempty

instance (X L : Finset V) : Decidable (Mixed X L) := by
  unfold Mixed; infer_instance

/-! ## Hierarchies (rooted full binary trees, represented by their clusters) -/

/-- `IsHier S H`: `H` is the family of clusters of a rooted full binary tree whose leaves are the
elements of the nonempty set `S`. -/
structure IsHier (S : Finset V) (H : Finset (Finset V)) : Prop where
  top_mem : S ∈ H
  subset_top : ∀ L ∈ H, L ⊆ S
  singleton_mem : ∀ v ∈ S, ({v} : Finset V) ∈ H
  nonempty : ∀ L ∈ H, L.Nonempty
  laminar : ∀ L ∈ H, ∀ M ∈ H, L ⊆ M ∨ M ⊆ L ∨ Disjoint L M
  binary : ∀ L ∈ H, 1 < L.card → ∃ L₁ ∈ H, ∃ L₂ ∈ H, Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L

/-- A *layout* of a graph with vertex set `V`: the clusters of a rooted full binary tree whose
leaves are the vertices. -/
structure Layout (V : Type*) [Fintype V] [DecidableEq V] where
  clusters : Finset (Finset V)
  isHier : IsHier (univ : Finset V) clusters

/-- The width of a layout: the maximum out complexity of its clusters. -/
def Layout.width (G : SimpleGraph V) [DecidableRel G.Adj] (U : Layout V) : ℕ :=
  U.clusters.sup (outCompl G)

/-- The module-width of `G`: the minimum width of a layout of `G`. -/
noncomputable def moduleWidth (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (Set.range fun U : Layout V => U.width G)

/-- The minimal `X`-mixed clusters of a family `H` of clusters: the `X`-mixed clusters all of whose
proper subclusters are monochromatic.  (In a hierarchy, these are exactly the mixed nodes whose
two children are monochromatic.) -/
def minMixed (H : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  H.filter fun L => Mixed X L ∧ ∀ M ∈ H, M ⊂ L → ¬ Mixed X M

/-- `h_U(X)`: the number of minimal `X`-mixed nodes. -/
def hcount (H : Finset (Finset V)) (X : Finset V) : ℕ :=
  (minMixed H X).card

/-- A set `D` of edges of the layout `U` (an edge is represented by the non-root cluster below
it) *separates* `X`: for all leaves `x ∈ X` and `y ∉ X`, some edge of `D` lies on the path of
the tree between `x` and `y`.  The edge above a cluster `c` lies on this path exactly when `c`
contains one of `x, y` but not the other.  Equivalently, no component of `U - D` contains both
a leaf in `X` and a leaf outside `X`. -/
def Separates (U : Layout V) (X : Finset V) (D : Finset (Finset V)) : Prop :=
  D ⊆ U.clusters.erase univ ∧
    ∀ x ∈ X, ∀ y, y ∉ X → ∃ c ∈ D, (x ∈ c ∧ y ∉ c) ∨ (x ∉ c ∧ y ∈ c)

/-- The separation cost `λ_U(X)`. -/
noncomputable def sepCost (U : Layout V) (X : Finset V) : ℕ :=
  sInf {n | ∃ D, Separates U X D ∧ D.card = n}

/-! ## The bounds of the paper -/

/-- The bound `c_{3.3}(k, r, t) = 2r + k(t + 2r)` of Lemma 3.3. -/
def recordBound (k r t : ℕ) : ℕ := 2 * r + k * (t + 2 * r)

/-- The bound `h₀ = 14r + 6 + k(10r + 4)` of Lemma 4.1. -/
def h0 (k r : ℕ) : ℕ := 14 * r + 6 + k * (10 * r + 4)

/-- The bound `c_{5.1}(k, r, t) = (4k + 3)((k + 3)t + 2(k + 1)r)` of Lemma 5.1. -/
def blockBound (k r t : ℕ) : ℕ := (4 * k + 3) * ((k + 3) * t + 2 * (k + 1) * r)

/-- The function `p(k, r) = 2 (c_{5.1}(k, r, 2h₀) + h₀ + 1)` of Theorem 1.3. -/
def pBound (k r : ℕ) : ℕ := 2 * (blockBound k r (2 * h0 k r) + h0 k r + 1)

end CwApprox
