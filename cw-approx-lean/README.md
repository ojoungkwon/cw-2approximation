# Lean formalization of "An FPT 2-approximation algorithm for clique-width"

This repository contains a Lean 4 / Mathlib formalization of the paper

> O-joung Kwon, *An FPT 2-approximation algorithm for clique-width*.

All results of the paper are formalized without `sorry`: Theorem 1.3, Proposition 2.1,
Lemmas 6.1 and 6.2, Proposition 6.3 (Claims 6.4–6.7), and Theorems 1.1 and 1.2 for the
algorithm of the paper. Running times are formalized by bounding the quantities that make them
up (see [Running times](#running-times)). A Korean version of this README is in
[`README.ko.md`](README.ko.md).

## Building

You need [elan](https://github.com/leanprover/elan) (the Lean version manager). Then

```
lake exe cache get   # download the compiled Mathlib
lake build
```

The toolchain is fixed in `lean-toolchain` (Lean `v4.37.0`) and Mathlib is pinned in
`lake-manifest.json` (commit `44f637c4`). With the Mathlib cache, building the project takes a
few minutes. The library contains about 18,000 lines.

`lakefile.toml` sets `allowNonModules = true`: Mathlib uses the module system and this project
does not; without the flag Lake repeats the resulting import warnings along every import path
and the build logs grow very large.

## Main results

[`CwApprox/MainResults.lean`](CwApprox/MainResults.lean) restates the main results with their
full hypotheses and prints the axioms they depend on. All of them depend only on `propext`,
`Classical.choice` and `Quot.sound`.

| Paper | Lean (in `CwApprox.MainResults`) | Proof |
|---|---|---|
| Theorem 1.3 (a layout of width ≤ k with λ_U(X) ≤ p(k, r) for every cluster X of T) | `theorem_1_3` | `normal_layout` (`Normal.lean`) |
| p(k, r) = O((r + 1)k³) | `pBound_bound` | `pBound_le` (`Normal.lean`) |
| Proposition 2.1 (mw ≤ cw ≤ 2·mw) | `proposition_2_1` | `moduleWidth_le_cliqueWidth_le` (`CliqueWidth.lean`) |
| Proposition 2.1, conversion to a 2k-expression with ≤ (2n − 1)(k² + 7k + 1) operations | `proposition_2_1_conversion` | `expr_of_layout_size` (`CliqueWidth.lean`) |
| Lemma 6.1 (λ ≤ p ⇔ placement with congestion ≤ p) | `lemma_6_1` | `routing_iff` (`Routing.lean`) |
| Lemma 6.2 (width ≤ w ⇔ class encoding with w labels) | `lemma_6_2` | `width_le_iff_classEnc` (`ClassEnc.lean`) |
| Proposition 6.3, correctness of the search | `proposition_6_3` | `dp_correct` (`DPStep.lean`) |
| Proposition 6.3, at most 2^{10000ξ²} states per node, ξ = (p + 1)(w + b + 1) | `proposition_6_3_states` | `Config.dpTab_ncard_le` (`DPCount.lean`) |
| Proposition 6.3, at most (2n − 1)·2^{30000ξ²} combinations in total | `proposition_6_3_work` | `Config.total_work_le` (`Work.lean`) |
| Claim 6.7, the auxiliary graphs live on O(ξ) vertices | `claim_6_7_cost` | `Config.merge_small` (`MergeCost.lean`) |
| Theorem 1.2, correctness of the algorithm | `theorem_1_2` | `runL_spec` (`Paper.lean`) |
| Theorem 1.2, at most n²·2^{34·10¹²·k¹⁰} combinations over all steps | `theorem_1_2_work` | `runWorkL_le` (`Paper.lean`) |
| Theorem 1.1 (failure ⇒ cw(G) > k; success ⇒ a 2k-expression) | `theorem_1_1` | `runL_cliqueWidth` (`Paper.lean`) |

Intermediate results (Lemmas 2.2, 2.3, 3.1, 3.3, 4.1, 5.1, 5.2, Corollaries 3.2, 4.2, Claims 4.2,
5.2, 6.4–6.7) are listed with their Lean names in the table of `README.ko.md`.

### Definitions to check

A formalization proves exactly the stated theorems, so the definitions are what should be
compared with the paper:

* `Layout V`, `IsHier` (`Basic.lean`, `Hier.lean`): a layout is given by its clusters.
* `outCompl G X`, `Layout.width G U`, `moduleWidth G` (`Basic.lean`).
* `cutRank G X` (`Basic.lean`): the rank over 𝔽₂ of the adjacency matrix between X and its
  complement.
* `sepCost U X` (`Basic.lean`): λ_U(X).
* `pBound k r` (`Basic.lean`): p(k, r).
* `CExpr`, `CExpr.Bounded`, `CExpr.Defines`, `CExpr.size`, `cliqueWidth G` (`CliqueWidth.lean`).
* `ClassEnc G H left w` (`ClassEnc.lean`).
* `runL G k vs` (`Paper.lean`): the algorithm of Theorem 1.2.

## Formalization choices

1. **Layouts as families of clusters.** A rooted full binary tree is determined by its clusters,
   so a layout is a set family `H` with `IsHier univ H`: it contains `V` and all singletons, its
   members are nonempty, it is laminar, and every non-singleton member is the disjoint union of
   two members. An edge of the tree is a non-root cluster (the edge to its parent).
2. **Minimal mixed nodes** are mixed clusters all of whose proper subclusters are monochromatic
   (equivalent for hierarchies).
3. **λ_U(X)** is defined as "for every x ∈ X and y ∉ X, the tree path between x and y contains an
   edge of D", which is the paper's condition on the components of U − D (`Separates`).
4. **Cut rank** is `Matrix.rank` of `cutMatrix G A` over `ZMod 2`.
5. **The record f(S)** uses the subspace K_C(S) of `V → 𝔽₂` (`Kspace`).
6. **Marking (Section 4.1)** uses the LCA closure "the root and the minimal clusters meeting Z and
   containing their Z-elements" (`IsMarked`); the bottom-up reconstruction is an induction on
   clusters (`rebuild`).
7. **Block shuffles (Section 5)** are stable sorts of the side subtrees of a path by a key
   (`PR.key`, `sortK`, `PR.ord`); Claim 5.2 is applied to each interval through the rectangle of
   Lemma 3.1 (`Interval.lean`).
8. **Blocks per path.** The new order of one path splits into at most
   (4k + 3)(number of record changes + 2) one-sided groups (`PR.path_reorder`), slightly stronger
   than the paper's count; the final constant is the paper's c_{5.1}(k, r, 2h).
9. **All paths.** Instead of shuffling one path at a time, the tree is rebuilt bottom-up by
   induction on clusters (`case_path`, `case_join`) with the invariants `Inv` and `BInv`.
10. **Clique-expressions** use natural-number labels; a k-expression uses labels below k. The
    construction of Proposition 2.1 follows the paper (`shiftE`, `joinAll`, `merge_exists`).
11. **Placements and congestion (Lemma 6.1).** A placement maps clusters of U to clusters of T and
    fixes the leaves; the congestion at t counts the edges of U with exactly one end placed below
    t. The fiber bound is proved by removing lowest nodes one at a time.
12. **Class encodings (Lemma 6.2)** keep the labels at all clusters as data, with
    ℓ_t(x) = φ_{t,i}(ℓ_{t_i}(x)) as a condition; the order of children is a function `left`.
13. **Port graphs (Proposition 6.3).** Positions are `Pos.tgt t i`, `Pos.lo t i` and `Pos.up t i`.
    A configuration `Config` collects the local choices at all nodes; consistency across an edge
    of T is `ConsEdge`.
14. **Q_e and comparison graphs** are defined on general rooted trees (`RTree`) with encodings
    (`Enc`); walks with exactly one marked arc are walks in a two-layer graph (`MGraph.walk`).
15. **States of the dynamic programming** keep the components of the paper: the local choice,
    𝒫_t (as a relation), the capped numbers of components and roots, and Reach_{t,0},
    Reach_{t,1}. The merge builds the auxiliary graphs L from these data only (`merge`).
16. **Tables** are computed bottom-up by recursion on |t| (`dpTab`); `dp_step` is the equation of
    Proposition 6.3 and `dp_accept` the acceptance test.
17. **Iterative compression.** Induced subgraphs G[S] live on the vertex type `{x // x ∈ S}`
    (`indG`); intermediate layouts are hierarchies on ground sets S ⊆ V. `run`
    (`Compress.lean`) is an abstract version of the procedure that chooses its encodings and
    layouts by existence; `runL` (`Paper.lean`) is the procedure of the paper.
18. **Counting states.** The dynamic programming uses only clean local choices (no data at
    invalid positions, `Clean`); realizable states are then determined by a finite code
    (`code`). The paper counts the local topology with O((p + 1) log(p + 2)) bits; here relations
    on pairs of positions are counted, which is coarser but still O(ξ²).
19. **Combinations.** The combinations at t are a local choice at t (`LocalChoices`) and, at an
    inner node, an entry of each child table; `dpTab_unfold` shows the table at t consists of
    their merges.
20. **The algorithm of the paper (`Paper.lean`).** The state `LEnc` is a layout of G[S] of width
    at most k with an order of children and a class encoding with k labels. The input encoding of
    a step is constructed as in the paper (`extEnc`: label (a, ε) with ε = [x ∼ v]); after an
    accepting step, the next state is the layout represented by good choices found by the search
    with its class encoding (`Good.classEnc`). Backtracking is replaced by choosing one of the
    good choices (`Classical.choose`).
21. **The vertex sets of the merge** are the valid positions at t and its children (`vertsH`) and
    the incidences decoded from the local choices (`vertsQ`); loops of the child relations (trivial
    walks) occur outside these sets, so the statement is "a loop without marks, or an arc inside
    the set".

## Running times

Lean and Mathlib have no standard cost model, so the running times are formalized through the
quantities that make them up:

* the number of combinations enumerated by the dynamic programming: at most 2^{30000ξ²} per node
  and (2n − 1)·2^{30000ξ²} per run of Proposition 6.3; at most (2i + 1)·2^{34·10¹²·k¹⁰} at the step
  of Theorem 1.2 with |S| = i and n²·2^{34·10¹²·k¹⁰} in total;
* the size of the auxiliary graphs of one merge: at most 18p + 3 positions and 144ξ incidences
  (Claim 6.7), so each combination is processed by transitive closures on O(ξ) vertices;
* the size of the input encoding of the step with |S| = i: at most 9(i + 1)(k + 1)² entries
  (`inEnc_entries`);
* the size of the 2k-expression of Proposition 2.1: at most (2n − 1)(k² + 7k + 1) operations.

Not formalized are the times of the elementary operations (a transitive closure on m vertices in
O(m³) time, comparing two adjacency rows in O(n) time, filling one table entry in O(1) time)
and constant factors; the constants above are much larger than necessary.

## Files

* `Basic.lean`, `Hier.lean`: definitions, hierarchies.
* `Records.lean`, `Aggregate.lean`: Section 2.2–3 (records, Lemma 3.1, Corollary 3.2, Lemma 3.3).
* `StageOne.lean`: Section 4 (Lemma 4.1, Corollary 4.2).
* `Minima.lean`, `Claim52.lean`, `Chain.lean`, `SortK.lean`, `Interval.lean`, `PathReorder.lean`,
  `Shuffle.lean`: Section 5 (Claim 5.2, Lemmas 5.1, 5.2).
* `Normal.lean`: Theorem 1.3.
* `CliqueWidth.lean`: clique-expressions, Proposition 2.1.
* `ClassEnc.lean`: Lemma 6.2. `Routing.lean`: Lemma 6.1.
* `Walks.lean`, `QGraph.lean`, `Compare.lean`, `TreeT.lean`, `PortGraph.lean`, `PortTree.lean`,
  `PortLayout.lean`, `PortBuild.lean`, `Search.lean`, `Count.lean`, `Local.lean`, `DPBase.lean`,
  `DPClean.lean`, `DP.lean`, `DPMerge.lean`, `DPStep.lean`: Proposition 6.3 and Claims 6.4–6.7.
* `Decide.lean`: Theorem 1.3 combined with Proposition 6.3.
* `Compress.lean`: induced subgraphs and the abstract procedure `run`.
* `DPCount.lean`, `Work.lean`, `MergeCost.lean`: counting states, combinations and the size of a
  merge.
* `Paper.lean`: the algorithm of the paper `runL`.
* `MainResults.lean`: the main results.

The build reports about 60 linter warnings (unused section variables that cannot be omitted
without changing hypotheses, and suggestions to replace `<;>` by `;` that do not apply to every
branch).

## About this formalization

The Lean code was written with Claude, an AI model by Anthropic.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
