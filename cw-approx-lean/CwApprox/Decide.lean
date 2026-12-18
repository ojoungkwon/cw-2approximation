import CwApprox.DPStep
import CwApprox.Normal
import CwApprox.CliqueWidth

/-!
# Deciding module-width with a given layout (Theorem 1.3 and Proposition 6.3 combined)

Given a layout `T` of `G` whose clusters have cut rank at most `r`, an ordering of the children
of `T`, and a class encoding of `G` on `T`, the dynamic programming of Proposition 6.3 with
`b = k` and `p = p(k, r)` (`pBound k r`) accepts if and only if the module-width of `G` is at
most `k`: by Theorem 1.3 a layout of width at most `k` can be chosen with `λ_U(X) ≤ p(k, r)` for
every cluster `X` of `T`, and by Proposition 6.3 the dynamic programming detects such layouts.
This is the correctness of the step that the algorithms of Theorems 1.1 and 1.2 perform with
the layout obtained in the previous step; their running times are not formalized.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- **Deciding `mw(G) ≤ k`.**  For `n ≥ 2` and `k ≥ 1`, let `T` be a layout of `G` whose
clusters have cut rank at most `r`, with children ordered by `leftT` and a class encoding `ET` of
`G` on `T` with `w` labels.  Then `mw(G) ≤ k` if and only if the table of the dynamic
programming of Proposition 6.3 for `b = k` and `p = p(k, r)` contains an accepted state at the
root.  Accepted states represent layouts of width at most `k` (`Config.Good.layout`). -/
theorem moduleWidth_le_iff_dp {k r w : ℕ} [NeZero k] (T : Layout V)
    {leftT : Finset V → Finset V} (hl : OrderedChildren T.clusters leftT)
    (ET : ClassEnc G T.clusters leftT w) (hr : ∀ X ∈ T.clusters, cutRank G X ≤ r)
    (hn : 1 < Fintype.card V) :
    moduleWidth G ≤ k ↔
      ∃ σ ∈ Config.dpTab (b := k) T.clusters leftT (pBound k r) ET univ, Config.Accept σ := by
  rw [← dp_correct T.isHier hl ET hn]
  constructor
  · intro h
    obtain ⟨O, hO⟩ := exists_layout (G := G)
    exact normal_layout T O (hO.le.trans h) hr
  · rintro ⟨U, hU, -⟩
    have hmem : U.width G ∈ Set.range fun U : Layout V => U.width G := ⟨U, rfl⟩
    exact (Nat.sInf_le hmem).trans hU

end CwApprox
