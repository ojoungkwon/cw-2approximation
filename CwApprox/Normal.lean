import CwApprox.StageOne
import CwApprox.Shuffle

/-!
# Theorem 1.3: a target layout with bounded separation cost

The proof processes the proper clusters of the input layout `T` in an order in which every
cluster comes after its proper subclusters (here: by increasing size).  For the current cluster
`X`, the block shuffles of Lemma 5.1 are applied to all `X`-mixed paths (`shuffle_step`, which
combines Lemmas 5.1 and 5.2 with the factor count of the proof of Theorem 1.3).  Factors of
earlier clusters lie on one side of `X` and survive (Lemma 5.2(ii)).
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- From a cover of `X` by `N` factors to the separation cost: delete the at most two boundary
edges of each factor. -/
theorem sepCost_le_of_cover (U : Layout V) {X : Finset V} {N : ℕ}
    (hX : FactorCover U.clusters X N) : sepCost U X ≤ 2 * N := by
  classical
  obtain ⟨P, hPN, hPf, hPc⟩ := hX
  set D : Finset (Finset V) := (P.biUnion fun p => ({p.1, p.2} : Finset (Finset V))).filter
    fun c => c ∈ U.clusters ∧ c ≠ univ with hD
  have hDcard : D.card ≤ 2 * N := by
    calc D.card ≤ (P.biUnion fun p => ({p.1, p.2} : Finset (Finset V))).card := card_filter_le _ _
      _ ≤ ∑ p ∈ P, ({p.1, p.2} : Finset (Finset V)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := sum_le_sum fun p _ => card_le_two
      _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hPN
  have hsep : Separates U X D := by
    refine ⟨fun c hc => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨-, hcU, hcu⟩ := mem_filter.1 hc
      exact mem_erase.2 ⟨hcu, hcU⟩
    · obtain ⟨p, hp, hxp⟩ := hPc x hx
      obtain ⟨⟨hu, hv⟩, hsub⟩ := hPf p hp
      have hm1 : p.1 ∈ P.biUnion fun p => ({p.1, p.2} : Finset (Finset V)) :=
        mem_biUnion.2 ⟨p, hp, by simp⟩
      have hm2 : p.2 ∈ P.biUnion fun p => ({p.1, p.2} : Finset (Finset V)) :=
        mem_biUnion.2 ⟨p, hp, by simp⟩
      have hyp : y ∉ p.1 \ p.2 := fun h => hy (hsub h)
      rw [mem_sdiff] at hxp hyp
      by_cases hy1 : y ∈ p.1
      · have hy2 : y ∈ p.2 := by by_contra h; exact hyp ⟨hy1, h⟩
        have hv' : p.2 ∈ U.clusters := by
          rcases hv with h | h
          · rw [h] at hy2; exact absurd hy2 (notMem_empty y)
          · exact h.1
        refine ⟨p.2, mem_filter.2 ⟨hm2, hv', ?_⟩, Or.inr ⟨hxp.2, hy2⟩⟩
        intro h; rw [h] at hxp; exact hxp.2 (mem_univ x)
      · refine ⟨p.1, mem_filter.2 ⟨hm1, hu, ?_⟩, Or.inl ⟨hxp.1, hy1⟩⟩
        intro h; rw [h] at hy1; exact hy1 (mem_univ y)
  unfold sepCost
  exact (Nat.sInf_le (show D.card ∈ {n | ∃ D, Separates U X D ∧ D.card = n} from
    ⟨D, hsep, rfl⟩)).trans hDcard

lemma sepCost_univ (U : Layout V) : sepCost U univ = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold sepCost
  exact Nat.sInf_le (show (∅ : Finset (Finset V)).card ∈
    {n | ∃ D, Separates U univ D ∧ D.card = n} from
    ⟨∅, ⟨empty_subset _, fun x _ y hy => absurd (mem_univ y) hy⟩, rfl⟩)

lemma blockBound_mono {k r t t' : ℕ} (h : t ≤ t') : blockBound k r t ≤ blockBound k r t' := by
  unfold blockBound
  apply Nat.mul_le_mul_left
  have := Nat.mul_le_mul_left (k + 3) h
  omega

omit [Fintype V] in
/-- Factor covers are preserved when all factors survive. -/
lemma FactorCover.transfer {H H' : Finset (Finset V)} {Y : Finset V} {N : ℕ}
    (hY : FactorCover H Y N)
    (hsurv : ∀ u v, IsFactor H u v → u \ v ⊆ Y → ∃ u' v', IsFactor H' u' v' ∧ u' \ v' = u \ v) :
    FactorCover H' Y N := by
  classical
  obtain ⟨P, hPN, hPf, hPc⟩ := hY
  have hex : ∀ p ∈ P, ∃ q : Finset V × Finset V, IsFactor H' q.1 q.2 ∧ q.1 \ q.2 = p.1 \ p.2 := by
    intro p hp
    obtain ⟨u', v', h1, h2⟩ := hsurv p.1 p.2 (hPf p hp).1 (hPf p hp).2
    exact ⟨(u', v'), h1, h2⟩
  choose! g hg using hex
  refine ⟨P.image g, card_image_le.trans hPN, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact ⟨(hg p hp).1, (hg p hp).2 ▸ (hPf p hp).2⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hPc x hx
    exact ⟨g p, mem_image_of_mem g hp, (hg p hp).2 ▸ hxp⟩

lemma compl_nonempty_of_ne_univ {X : Finset V} (h : X ≠ univ) : Xᶜ.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hn
  exact h hn

/-- **Theorem 1.3.** There is a function `p(k, r) = O((r + 1)k³)` (`pBound`) such that if `O` is a
layout of width at most `k` and every cluster of `T` has cut rank at most `r`, then `G` has a layout
`U` of width at most `k` with `λ_U(X) ≤ p(k, r)` for every cluster `X` of `T`. -/
theorem normal_layout {k r : ℕ} (T O : Layout V) (hO : O.width G ≤ k)
    (hT : ∀ X ∈ T.clusters, cutRank G X ≤ r) :
    ∃ U : Layout V, U.width G ≤ k ∧ ∀ X ∈ T.clusters, sepCost U X ≤ pBound k r := by
  classical
  obtain ⟨U0, hU0, hh0⟩ := all_minima (G := G) T O hO hT
  set N := blockBound k r (2 * h0 k r) + h0 k r + 1 with hN
  have key : ∀ n, ∃ U : Layout V, U.width G ≤ k ∧
      (∀ Y ∈ T.clusters, hcount U.clusters Y ≤ h0 k r) ∧
      ∀ X ∈ T.clusters, X ≠ univ → X.card ≤ n → FactorCover U.clusters X N := by
    intro n
    induction n with
    | zero =>
      refine ⟨U0, hU0, hh0, fun X hX _ hc => ?_⟩
      have := T.isHier.card_pos hX
      omega
    | succ n ih =>
      obtain ⟨U, hU, hhU, hcov⟩ := ih
      set Q := T.clusters.filter fun X => X ≠ univ ∧ X.card = n + 1 with hQ
      have step : ∀ s ⊆ Q, ∃ U' : Layout V, U'.width G ≤ k ∧
          (∀ Y ∈ T.clusters, hcount U'.clusters Y ≤ h0 k r) ∧
          (∀ X ∈ T.clusters, X ≠ univ → X.card ≤ n → FactorCover U'.clusters X N) ∧
          ∀ X ∈ s, FactorCover U'.clusters X N := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact fun _ => ⟨U, hU, hhU, hcov, fun X hX => absurd hX (notMem_empty X)⟩
        | insert X s hXs ihs =>
          intro hsub
          obtain ⟨U₁, hU₁, hh₁, hc₁, hs₁⟩ := ihs ((subset_insert X s).trans hsub)
          obtain ⟨hXT, hXu, hXc⟩ := mem_filter.1 (hsub (mem_insert_self X s))
          obtain ⟨U₂, hU₂, hcompat, hsurv, hcover⟩ := shuffle_step (G := G) U₁ hU₁ X
            (T.isHier.nonempty X hXT) (compl_nonempty_of_ne_univ hXu) (hT X hXT) (hh₁ X hXT)
          have side : ∀ Y ∈ T.clusters, Y ≠ X → Y.card ≤ n + 1 → ∀ u v : Finset V,
              u \ v ⊆ Y → (u \ v ⊆ X ∨ u \ v ⊆ Xᶜ) := by
            intro Y hY hYX hYc u v hsub'
            rcases T.isHier.laminar Y hY X hXT with h | h | h
            · left; exact hsub'.trans h
            · exfalso
              have := card_le_card h
              have : X = Y := eq_of_subset_of_card_le h (by omega)
              exact hYX this.symm
            · right
              exact hsub'.trans fun y hy => mem_compl.2 fun hyX => disjoint_left.1 h hy hyX
          refine ⟨U₂, hU₂, fun Y hY => (hcompat Y (T.compatible hXT hY)).le.trans (hh₁ Y hY),
            ?_, ?_⟩
          · intro Y hY hYu hYc
            apply (hc₁ Y hY hYu hYc).transfer
            intro u v hf hsub'
            refine hsurv u v hf (side Y hY ?_ (by omega) u v hsub')
            rintro rfl
            omega
          · intro Y hY
            rcases mem_insert.1 hY with hYX | hYs
            · rw [hYX]; exact hcover
            · apply (hs₁ Y hYs).transfer
              intro u v hf hsub'
              obtain ⟨hYT, -, hYc⟩ := mem_filter.1 (hsub (mem_insert_of_mem hYs))
              refine hsurv u v hf (side Y hYT ?_ (by omega) u v hsub')
              intro hYX
              rw [hYX] at hYs
              exact hXs hYs
      obtain ⟨U', h1, h2, h3, h4⟩ := step Q subset_rfl
      refine ⟨U', h1, h2, fun X hX hXu hXc => ?_⟩
      by_cases hc : X.card ≤ n
      · exact h3 X hX hXu hc
      · exact h4 X (mem_filter.2 ⟨hX, hXu, by omega⟩)
  obtain ⟨U, hU, -, hcov⟩ := key (Fintype.card V)
  refine ⟨U, hU, fun X hX => ?_⟩
  by_cases hXu : X = univ
  · rw [hXu, sepCost_univ]; exact Nat.zero_le _
  · have := sepCost_le_of_cover U (hcov X hX hXu (card_le_univ X))
    unfold pBound
    omega

/-- The asymptotic bound `p(k, r) = O((r + 1)k³)`: for `k ≥ 1`, `p(k, r) ≤ 2794 (r + 1) k³`. -/
theorem pBound_le {k r : ℕ} (hk : 1 ≤ k) : pBound k r ≤ 2794 * (r + 1) * k ^ 3 := by
  unfold pBound blockBound h0
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  nlinarith [Nat.zero_le r, Nat.zero_le (r * k), Nat.zero_le (r * k ^ 2), Nat.zero_le (r * k ^ 3)]

end CwApprox
