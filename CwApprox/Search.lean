import CwApprox.PortBuild

/-!
# Proposition 6.3: the global characterization

Combining Claims 6.4–6.6: `G` has a layout `U` of width at most `b` with `λ_U(X) ≤ p` for every
cluster `X` of `T` if and only if there are consistent local choices on `T`, satisfying the local
conditions, for which `H` is connected with exactly one root and neither comparison graph has a
closed walk with exactly one marked arc.  The dynamic programming over `T` that decides the
right-hand side is in `CwApprox.DP`.
-/

open Finset Relation

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
/-- Every layout admits an order on the children of its internal nodes. -/
lemma exists_orderedChildren {H : Finset (Finset V)} (hH : IsHier univ H) :
    ∃ left : Finset V → Finset V, OrderedChildren H left := by
  classical
  have hex : ∀ t, ∃ L, t ∈ H → 1 < t.card → L ∈ H ∧ t \ L ∈ H ∧ L ⊆ t ∧ L.Nonempty ∧
      (t \ L).Nonempty := by
    intro t
    by_cases h : t ∈ H ∧ 1 < t.card
    · obtain ⟨L₁, h1, L₂, h2, hd, hu⟩ := hH.binary t h.1 h.2
      have he : t \ L₁ = L₂ := by
        rw [← hu, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]; exact hd.symm
      refine ⟨L₁, fun _ _ => ⟨h1, he ▸ h2, hu ▸ subset_union_left, hH.nonempty _ h1,
        he ▸ hH.nonempty _ h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose left hleft using hex
  exact ⟨left, fun t ht hc => hleft t ht hc⟩

/-- The leaves of `T` and the target leaves of `H`. -/
def LeafT (X : Finset V) : Prop := ∃ x, X = {x}

variable {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w b p : ℕ}

/-- The comparison graph for `e`, built from the class encoding `ET` on `T` and the choices `χ`. -/
abbrev cmpGraph (ET : ClassEnc G HT leftT w) (χ : Config V b) (e : Bool) :=
  Carc (hArc HT) (encOf leftT ET) χ.harc χ.encH LeafT (fun X => χ.hat HT (pick X)) e

/-- No closed walk with exactly one marked arc in either comparison graph. -/
def NoBadWalk (ET : ClassEnc G HT leftT w) (χ : Config V b) : Prop :=
  ∀ e, ¬ ∃ ω, MGraph.walk (cmpGraph ET χ e) (ω, 0) (ω, 1)

omit [DecidableRel G.Adj] in
/-- **Claim 6.6 for port graphs.** -/
theorem Config.Good.noBadWalk_iff {χ : Config V b} {ρ : Pos V} (hg : χ.Good HT p ρ)
    (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (ET : ClassEnc G HT leftT w)
    (hn : 1 < Fintype.card V) : NoBadWalk ET χ ↔ χ.DefinesG HT G := by
  have hsing : ∀ x : V, ({x} : Finset V) ≠ univ := by
    intro x e
    have := congrArg Finset.card e
    rw [card_singleton, card_univ] at this
    omega
  have key := compare_good_iff (E₁ := encOf leftT ET) (E₂ := χ.encH) (Lf := LeafT)
    (hat := fun X => χ.hat HT (pick X)) (treeOf hT) hg.tree (fun X Y => G.Adj (pick X) (pick Y))
    (by
      rintro X ⟨x, rfl⟩
      exact ⟨hArc_singleton_leaf hT x, _, (hT.singleton_mem x (mem_univ x)), hsing x, rfl⟩)
    (by
      rintro X ⟨x, rfl⟩
      rw [pick_singleton]
      exact ⟨hg.hat_leaf hT x, hg.hat_has_par hT x⟩)
    (by
      rintro X Y ⟨x, rfl⟩ ⟨y, rfl⟩ hne e
      rw [pick_singleton, pick_singleton]
      exact adjVal_of_iff ET hT hl (fun h => hne (by rw [h])) e)
  unfold NoBadWalk
  rw [show (∀ e, ¬ ∃ ω, MGraph.walk (cmpGraph ET χ e) (ω, 0) (ω, 1)) ↔
      (∀ e, ¬ ∃ ω, MGraph.walk (Carc (treeOf hT).arc (encOf leftT ET) hg.tree.arc χ.encH LeafT
        (fun X => χ.hat HT (pick X)) e) (ω, 0) (ω, 1)) from Iff.rfl, key]
  constructor
  · intro h x y hxy e hv
    have := h {x} {y} ⟨x, rfl⟩ ⟨y, rfl⟩ (fun h' => hxy (singleton_injective h')) e
    simp only [pick_singleton] at this
    exact this hv
  · rintro h X Y ⟨x, rfl⟩ ⟨y, rfl⟩ hne e hv
    simp only [pick_singleton] at hv ⊢
    exact h x y (fun h' => hne (by rw [h'])) e hv

/-- **Proposition 6.3, the characterization behind the search.**  For `n ≥ 2` and `b ≥ 1`, `G`
has a layout of width at most `b` with `λ_U(X) ≤ p` for every cluster `X` of `T` if and only if
some consistent local choices on `T` satisfy the local conditions, give a connected `H` with
exactly one root, and leave no closed walk with exactly one marked arc in either comparison
graph.  Such choices represent a layout with these properties. -/
theorem search_iff (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) (hn : 1 < Fintype.card V) (hb : 0 < b) :
    (∃ U : Layout V, U.width G ≤ b ∧ ∀ X ∈ HT, sepCost U X ≤ p) ↔
      ∃ χ : Config V b, ∃ ρ, χ.Good HT p ρ ∧ NoBadWalk ET χ := by
  constructor
  · rintro ⟨U, hw, hsep⟩
    obtain ⟨leftU, hlU⟩ := exists_orderedChildren U.isHier
    have hwU : ∀ t ∈ U.clusters, outCompl G t ≤ b := fun t ht =>
      (Finset.le_sup (f := outCompl G) ht).trans hw
    obtain ⟨EU⟩ := (width_le_iff_classEnc U.isHier hlU hb).1 hwU
    obtain ⟨χ, ρ, hg, hdef, -⟩ := exists_config hT hl U hlU EU hn hsep
    exact ⟨χ, ρ, hg, (hg.noBadWalk_iff hT hl ET hn).2 hdef⟩
  · rintro ⟨χ, ρ, hg, hnb⟩
    have hdef := (hg.noBadWalk_iff hT hl ET hn).1 hnb
    exact ⟨hg.layout hT, hg.width_le hT hb G hdef, hg.sepCost_le hT⟩

end CwApprox
