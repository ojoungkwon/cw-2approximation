import CwApprox.Normal
import CwApprox.CliqueWidth
import CwApprox.Routing
import CwApprox.ClassEnc
import CwApprox.DPStep
import CwApprox.Work
import CwApprox.MergeCost
import CwApprox.Paper

/-!
# Main results

The main statements of the paper, restated with their full hypotheses.  Each is proved by the
named declaration of the development; the `#print axioms` commands at the end show that only the
standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.

The definitions to compare with the paper:

* `Layout V` (`Basic.lean`): a layout, given by its clusters (`IsHier univ`);
* `outCompl G X` and `Layout.width G U` (`Basic.lean`): out complexity and width;
* `moduleWidth G` (`Basic.lean`): the minimum width of a layout;
* `cutRank G X` (`Basic.lean`): the rank over `𝔽₂` of the adjacency matrix between `X` and its
  complement;
* `sepCost U X` (`Basic.lean`): `λ_U(X)`, the minimum number of edges of `U` separating `X`;
* `pBound k r` (`Basic.lean`): the bound `p(k, r)` of Theorem 1.3;
* `CExpr`, `CExpr.Bounded`, `CExpr.Defines`, `cliqueWidth G` (`CliqueWidth.lean`):
  clique-expressions and clique-width;
* `ClassEnc G H left w` (`ClassEnc.lean`): class encodings;
* `runL G k vs` (`Paper.lean`): the algorithm of Theorem 1.2.
-/

open Finset

namespace CwApprox.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 1.3.**  If `G` has a layout of width at most `k` and `T` is a layout whose clusters
have cut rank at most `r`, then `G` has a layout `U` of width at most `k` with
`λ_U(X) ≤ p(k, r)` for every cluster `X` of `T`. -/
theorem theorem_1_3 {k r : ℕ} (T O : Layout V) (hO : O.width G ≤ k)
    (hT : ∀ X ∈ T.clusters, cutRank G X ≤ r) :
    ∃ U : Layout V, U.width G ≤ k ∧ ∀ X ∈ T.clusters, sepCost U X ≤ pBound k r :=
  normal_layout T O hO hT

/-- `p(k, r) = O((r + 1) k³)`. -/
theorem pBound_bound {k r : ℕ} (hk : 1 ≤ k) : pBound k r ≤ 2794 * (r + 1) * k ^ 3 :=
  pBound_le hk

/-- **Proposition 2.1.**  `mw(G) ≤ cw(G) ≤ 2 mw(G)`. -/
theorem proposition_2_1 [Nonempty V] :
    moduleWidth G ≤ cliqueWidth G ∧ cliqueWidth G ≤ 2 * moduleWidth G :=
  moduleWidth_le_cliqueWidth_le

/-- **Proposition 2.1, the conversion.**  A layout of width at most `k` gives a `2k`-expression
for `G` with at most `(2n - 1)(k² + 7k + 1)` operations. -/
theorem proposition_2_1_conversion {k : ℕ} (hk : 1 ≤ k) (U : Layout V) (hU : U.width G ≤ k) :
    ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G ∧
      e.size ≤ (2 * Fintype.card V - 1) * (k * k + 7 * k + 1) :=
  expr_of_layout_size hk U hU

/-- **Lemma 6.1.**  `λ_U(X) ≤ p` for every cluster `X` of `T` if and only if `U` has a placement
into `T` with congestion at most `p`. -/
theorem lemma_6_1 (T U : Layout V) (p : ℕ) :
    (∀ X ∈ T.clusters, sepCost U X ≤ p) ↔
      ∃ π, IsPlacement T.clusters U.clusters π ∧
        ∀ t ∈ T.clusters, t ≠ univ → congestion U.clusters π t ≤ p :=
  routing_iff T U p

/-- **Lemma 6.2.**  A layout with ordered children has width at most `w` if and only if `G`
admits a class encoding on it with `w` labels. -/
theorem lemma_6_2 {H : Finset (Finset V)} {left : Finset V → Finset V} (hH : IsHier univ H)
    (hl : OrderedChildren H left) {w : ℕ} (hw : 1 ≤ w) :
    (∀ t ∈ H, outCompl G t ≤ w) ↔ Nonempty (ClassEnc G H left w) :=
  width_le_iff_classEnc hH hl hw

/-- **Proposition 6.3 (correctness of the search).**  For `n ≥ 2`, `G` has a layout `U` of width
at most `b` with `λ_U(X) ≤ p` for every cluster `X` of `T` if and only if the table of the
dynamic programming at the root of `T` contains a state passing the acceptance test. -/
theorem proposition_6_3 [Nonempty V] {b : ℕ} [NeZero b] {HT : Finset (Finset V)}
    {leftT : Finset V → Finset V} {w p : ℕ} (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) (hn : 1 < Fintype.card V) :
    (∃ U : Layout V, U.width G ≤ b ∧ ∀ X ∈ HT, sepCost U X ≤ p) ↔
      ∃ σ ∈ Config.dpTab (b := b) HT leftT p ET univ, Config.Accept σ :=
  dp_correct hT hl ET hn

/-- **Proposition 6.3 (states).**  Every table has at most `2^{10000 ξ²}` states,
`ξ = (p + 1)(w + b + 1)`. -/
theorem proposition_6_3_states [Nonempty V] {b : ℕ} [NeZero b] {HT : Finset (Finset V)}
    {leftT : Finset V → Finset V} {w p : ℕ} (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    (Config.dpTab (b := b) HT leftT p ET t).Finite ∧
      (Config.dpTab (b := b) HT leftT p ET t).ncard ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) :=
  Config.dpTab_ncard_le hT hl ET ht

/-- **Proposition 6.3 (work).**  Over the `2n - 1` nodes of `T`, the dynamic programming
enumerates at most `(2n - 1) 2^{30000 ξ²}` combinations of a local choice and child states. -/
theorem proposition_6_3_work [Nonempty V] {b : ℕ} [NeZero b] {HT : Finset (Finset V)}
    {leftT : Finset V → Finset V} {w p : ℕ} (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) :
    ∑ t ∈ HT, Config.work (b := b) HT leftT p ET t ≤
      (2 * Fintype.card V - 1) * 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) :=
  Config.total_work_le hT hl ET

/-- **Claim 6.7 (cost).**  For every combination enumerated at `t` that passes the consistency
test at the edges below `t`, every arc of the auxiliary graphs `L` of the merge is a loop
without marks or joins two vertices of sets of at most `18p + 3` positions and at most `144ξ`
incidences. -/
theorem claim_6_7_cost [Nonempty V] {b : ℕ} [NeZero b] {HT : Finset (Finset V)}
    {leftT : Finset V → Finset V} {w p : ℕ} (ET : ClassEnc G HT leftT w) (hT : IsHier univ HT)
    (hl : OrderedChildren HT leftT) {t : Finset V} (ht : t ∈ HT) {c : Config V b}
    {σs : Bool → Config.St V w b} (hc : c ∈ Config.LocalChoices HT p t)
    (hR : 1 < t.card → ∀ cc, σs cc ∈ Config.dpTab HT leftT p ET (Config.kid leftT t cc))
    (hcons : 1 < t.card → ∀ cc, (Config.glue HT leftT t c σs).ConsEdge (Config.kid leftT t cc)) :
    (Config.vertsH HT leftT p t).card ≤ 18 * p + 3 ∧
      (Config.vertsQ HT leftT p t c σs).card ≤ 144 * ((p + 1) * (w + b + 1)) ∧
      (∀ u v j, Config.mergeH HT leftT t c σs u v j →
        (u = v ∧ j = 0) ∨ (u ∈ Config.vertsH HT leftT p t ∧ v ∈ Config.vertsH HT leftT p t)) ∧
      ∀ e u v j, Config.mergeQ HT leftT ET t c σs e u v j →
        (u = v ∧ j = 0) ∨
          (u ∈ Config.vertsQ HT leftT p t c σs ∧ v ∈ Config.vertsQ HT leftT p t c σs) :=
  Config.merge_small ET hT hl ht hc hR hcons

/-- **Theorem 1.2 (correctness).**  For any ordering `vs` of the vertices, the algorithm succeeds
if and only if `mw(G) ≤ k`, and then it returns a layout of `G` of width at most `k` (together
with a class encoding of `G` on it with `k` labels, `LEnc.E`). -/
theorem theorem_1_2 {k : ℕ} [NeZero k] [Nonempty V] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    ((runL G k vs).isSome ↔ moduleWidth G ≤ k) ∧
      ∀ s, runL G k vs = some s →
        s.S = univ ∧ ∃ U : Layout V, U.clusters = s.H ∧ U.width G ≤ k :=
  runL_spec hnd hall

/-- **Theorem 1.2 (work).**  The dynamic programming of the algorithm enumerates at most
`n² 2^{34·10¹² k¹⁰}` combinations over all steps. -/
theorem theorem_1_2_work {k : ℕ} [NeZero k] [Nonempty V] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    runWorkL G k vs ≤ Fintype.card V ^ 2 * 2 ^ (34000000000000 * k ^ 10) :=
  runWorkL_le hnd hall

/-- **Theorem 1.1 (correctness).**  If the algorithm fails, then `cw(G) > k`; otherwise its layout
gives a clique-expression of `G` with at most `2k` labels and at most `(2n - 1)(k² + 7k + 1)`
operations. -/
theorem theorem_1_1 {k : ℕ} [NeZero k] [Nonempty V] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    (runL G k vs = none → k < cliqueWidth G) ∧
      ∀ s, runL G k vs = some s → ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G ∧
        e.size ≤ (2 * Fintype.card V - 1) * (k * k + 7 * k + 1) :=
  runL_cliqueWidth hnd hall

end CwApprox.MainResults

#print axioms CwApprox.MainResults.theorem_1_3
#print axioms CwApprox.MainResults.pBound_bound
#print axioms CwApprox.MainResults.proposition_2_1
#print axioms CwApprox.MainResults.proposition_2_1_conversion
#print axioms CwApprox.MainResults.lemma_6_1
#print axioms CwApprox.MainResults.lemma_6_2
#print axioms CwApprox.MainResults.proposition_6_3
#print axioms CwApprox.MainResults.proposition_6_3_states
#print axioms CwApprox.MainResults.proposition_6_3_work
#print axioms CwApprox.MainResults.claim_6_7_cost
#print axioms CwApprox.MainResults.theorem_1_2
#print axioms CwApprox.MainResults.theorem_1_2_work
#print axioms CwApprox.MainResults.theorem_1_1
