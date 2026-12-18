import CwApprox.QGraph

/-!
# Comparison graphs (Claim 6.6)

Two encoded trees `R₁` (the input layout `T`, with the graph `Q_e(T)`) and `R₂` (the port graph
`H`, with the graph `Q_{1-e}(H)`) are compared through their leaves: `Lf` is the set of leaves of
`R₁` and `hat x` is the leaf of `R₂` identified with `x`.  The comparison graph for `e` is the
disjoint union of `Q_e(R₁)` and `Q_{1-e}(R₂)` with an arc `t₁(x) → s₂(x̂)` and a marked arc
`t₂(x̂) → s₁(x)` for every leaf `x`.  Here `s(x)` and `t(x)` are the vertices `(x, a, lab x, ↑)` and
`(x, a, lab x, ↓)` at the parent incidence of `x` (the parent `a` is unique).

`compare_bad_iff`: the comparison graph for `e` has a closed walk with exactly one marked arc if
and only if some pair of distinct leaves gets the value `e` in `R₁` and `1 - e` in `R₂`.
`compare_good_iff` (Claim 6.6): if the encoding on `R₁` defines a graph `Adj`, then neither
comparison graph has such a walk if and only if the encoding on `R₂` defines the same graph
under the identification `x̂ = x`.
-/

open Relation

namespace CwApprox

variable {N₁ N₂ Λ₁ Λ₂ : Type*}

section Defs

variable (arc₁ : N₁ → N₁ → Prop) (E₁ : Enc N₁ Λ₁) (arc₂ : N₂ → N₂ → Prop) (E₂ : Enc N₂ Λ₂)
  (Lf : N₁ → Prop) (hat : N₁ → N₂)

/-- The arcs of the comparison graph for `e`; marked arcs carry one mark. -/
inductive Carc (e : Bool) :
    (N₁ × N₁ × Λ₁ × Bool) ⊕ (N₂ × N₂ × Λ₂ × Bool) →
    (N₁ × N₁ × Λ₁ × Bool) ⊕ (N₂ × N₂ × Λ₂ × Bool) → ℕ → Prop
  | inT {q q'} : Qarc arc₁ E₁ e q q' → Carc e (Sum.inl q) (Sum.inl q') 0
  | inH {r r'} : Qarc arc₂ E₂ (!e) r r' → Carc e (Sum.inr r) (Sum.inr r') 0
  | cross {x a a'} : Lf x → arc₁ a x → arc₂ a' (hat x) →
      Carc e (Sum.inl (x, a, E₁.lab x, false)) (Sum.inr (hat x, a', E₂.lab (hat x), true)) 0
  | back {x a a'} : Lf x → arc₁ a x → arc₂ a' (hat x) →
      Carc e (Sum.inr (hat x, a', E₂.lab (hat x), false)) (Sum.inl (x, a, E₁.lab x, true)) 1

end Defs

variable {arc₁ : N₁ → N₁ → Prop} {E₁ : Enc N₁ Λ₁} {arc₂ : N₂ → N₂ → Prop} {E₂ : Enc N₂ Λ₂}
  {Lf : N₁ → Prop} {hat : N₁ → N₂} {e : Bool}

/-- Unmarked reachability in the comparison graph. -/
def U0 (C : MGraph ((N₁ × N₁ × Λ₁ × Bool) ⊕ (N₂ × N₂ × Λ₂ × Bool))) :=
  ReflTransGen fun a b => C a b 0

lemma U0_cross {q : N₁ × N₁ × Λ₁ × Bool} {r : N₂ × N₂ × Λ₂ × Bool}
    (h : U0 (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (Sum.inl q) (Sum.inr r)) :
    ∃ y b b', Lf y ∧ arc₁ b y ∧ arc₂ b' (hat y) ∧
      ReflTransGen (Qarc arc₁ E₁ e) q (y, b, E₁.lab y, false) ∧
      ReflTransGen (Qarc arc₂ E₂ (!e)) (hat y, b', E₂.lab (hat y), true) r := by
  let Inv : (N₁ × N₁ × Λ₁ × Bool) ⊕ (N₂ × N₂ × Λ₂ × Bool) → Prop := fun z =>
    match z with
    | Sum.inl q' => ReflTransGen (Qarc arc₁ E₁ e) q q'
    | Sum.inr r' => ∃ y b b', Lf y ∧ arc₁ b y ∧ arc₂ b' (hat y) ∧
        ReflTransGen (Qarc arc₁ E₁ e) q (y, b, E₁.lab y, false) ∧
        ReflTransGen (Qarc arc₂ E₂ (!e)) (hat y, b', E₂.lab (hat y), true) r'
  have key : ∀ z, U0 (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (Sum.inl q) z → Inv z := by
    intro z hz
    induction hz with
    | refl => exact ReflTransGen.refl
    | @tail z z' _ hzz' ih =>
      cases hzz' with
      | inT hq => exact ReflTransGen.tail ih hq
      | inH hr =>
        obtain ⟨y, b, b', h1, h2, h3, h4, h5⟩ := ih
        exact ⟨y, b, b', h1, h2, h3, h4, h5.tail hr⟩
      | cross hx ha ha' => exact ⟨_, _, _, hx, ha, ha', ih, ReflTransGen.refl⟩
  exact key _ h

/-- A closed walk with exactly one marked arc in the comparison graph. -/
theorem compare_bad_iff :
    (∃ ω, MGraph.walk (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (ω, 0) (ω, 1)) ↔
      ∃ x y a a' b b', Lf x ∧ Lf y ∧ arc₁ a x ∧ arc₂ a' (hat x) ∧ arc₁ b y ∧ arc₂ b' (hat y) ∧
        ReflTransGen (Qarc arc₁ E₁ e) (x, a, E₁.lab x, true) (y, b, E₁.lab y, false) ∧
        ReflTransGen (Qarc arc₂ E₂ (!e)) (hat y, b', E₂.lab (hat y), true)
          (hat x, a', E₂.lab (hat x), false) := by
  constructor
  · rintro ⟨ω, hw⟩
    let C := Carc arc₁ E₁ arc₂ E₂ Lf hat e
    let Inv : _ × ℕ → Prop := fun z =>
      (z.2 = 0 → U0 C ω z.1) ∧
      (z.2 = 1 → ∃ x a a', Lf x ∧ arc₁ a x ∧ arc₂ a' (hat x) ∧
        U0 C ω (Sum.inr (hat x, a', E₂.lab (hat x), false)) ∧
        U0 C (Sum.inl (x, a, E₁.lab x, true)) z.1)
    have key : ∀ z, MGraph.walk C (ω, 0) z → Inv z := by
      intro z hz
      induction hz with
      | refl => exact ⟨fun _ => ReflTransGen.refl, fun h => absurd h (by simp)⟩
      | @tail z z' _ hzz' ih =>
        obtain ⟨z1, z2⟩ := z
        obtain ⟨z1', z2'⟩ := z'
        obtain ⟨j, hC, e1, e2⟩ := hzz'
        simp only at e1 e2 hC ih ⊢
        rcases Nat.lt_or_ge j 1 with hj | hj
        · have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · exact (ih.1 (by omega)).tail hC
          · obtain ⟨x, a, a', h1', h2', h3', h4', h5'⟩ := ih.2 (by omega)
            exact ⟨x, a, a', h1', h2', h3', h4', h5'.tail hC⟩
        · have hz0 : z2 = 0 := by omega
          have hz1 : z2' = 1 := by omega
          have hj1 : j = 1 := by omega
          subst hj1
          refine ⟨fun h => by omega, fun _ => ?_⟩
          cases hC with
          | back hx ha ha' => exact ⟨_, _, _, hx, ha, ha', ih.1 hz0, ReflTransGen.refl⟩
    obtain ⟨x, a, a', hx, ha, ha', h1, h2⟩ := (key _ hw).2 rfl
    obtain ⟨y, b, b', hy, hb, hb', k1, k2⟩ := U0_cross (h2.trans h1)
    exact ⟨x, y, a, a', b, b', hx, hy, ha, ha', hb, hb', k1, k2⟩
  · rintro ⟨x, y, a, a', b, b', hx, hy, ha, ha', hb, hb', k1, k2⟩
    refine ⟨Sum.inl (x, a, E₁.lab x, true), ?_⟩
    have l1 : MGraph.walk (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (Sum.inl (x, a, E₁.lab x, true), 0)
        (Sum.inl (y, b, E₁.lab y, false), 0) := by
      have := ReflTransGen.lift (p := MGraph.lstep (Carc arc₁ E₁ arc₂ E₂ Lf hat e))
        (fun q => ((Sum.inl q : (N₁ × N₁ × Λ₁ × Bool) ⊕
        (N₂ × N₂ × Λ₂ × Bool)), 0)) (fun q q' h => (⟨0, Carc.inT h, rfl, by simp⟩ :
          MGraph.lstep (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (Sum.inl q, 0) (Sum.inl q', 0))) _ _ k1
      exact this
    have l2 : MGraph.walk (Carc arc₁ E₁ arc₂ E₂ Lf hat e)
        (Sum.inr (hat y, b', E₂.lab (hat y), true), 0)
        (Sum.inr (hat x, a', E₂.lab (hat x), false), 0) := by
      have := ReflTransGen.lift (p := MGraph.lstep (Carc arc₁ E₁ arc₂ E₂ Lf hat e))
        (fun r => ((Sum.inr r : (N₁ × N₁ × Λ₁ × Bool) ⊕
        (N₂ × N₂ × Λ₂ × Bool)), 0)) (fun r r' h => (⟨0, Carc.inH h, rfl, by simp⟩ :
          MGraph.lstep (Carc arc₁ E₁ arc₂ E₂ Lf hat e) (Sum.inr r, 0) (Sum.inr r', 0))) _ _ k2
      exact this
    have s1 := MGraph.walk_single (i := 0) (Carc.cross (e := e) (E₁ := E₁) (E₂ := E₂) hy hb hb')
      (by simp)
    have s2 := MGraph.walk_single (i := 0) (Carc.back (e := e) (E₁ := E₁) (E₂ := E₂) hx ha ha')
      (by simp)
    exact ((l1.trans s1).trans l2).trans s2

/-- Claim 6.5 applied on both sides. -/
theorem compare_bad_iff_adj (R₁ : RTree N₁) (R₂ : RTree N₂)
    (hLf : ∀ x, Lf x → IsLeafOf R₁.arc x ∧ ∃ a, R₁.arc a x)
    (hhat : ∀ x, Lf x → IsLeafOf R₂.arc (hat x) ∧ ∃ a, R₂.arc a (hat x)) :
    (∃ ω, MGraph.walk (Carc R₁.arc E₁ R₂.arc E₂ Lf hat e) (ω, 0) (ω, 1)) ↔
      ∃ x y, Lf x ∧ Lf y ∧ x ≠ y ∧ AdjVal R₁.arc E₁ x y e ∧
        AdjVal R₂.arc E₂ (hat y) (hat x) (!e) := by
  rw [compare_bad_iff]
  constructor
  · rintro ⟨x, y, a, a', b, b', hx, hy, ha, ha', hb, hb', k1, k2⟩
    obtain ⟨hne, hv⟩ := (RTree.Q_path_iff e (hLf x hx).1 (hLf y hy).1 ha hb).1 k1
    obtain ⟨-, hv'⟩ := (RTree.Q_path_iff (!e) (hhat y hy).1 (hhat x hx).1 hb' ha').1 k2
    exact ⟨x, y, hx, hy, hne, hv, hv'⟩
  · rintro ⟨x, y, hx, hy, hne, hv, hv'⟩
    obtain ⟨a, ha⟩ := (hLf x hx).2
    obtain ⟨b, hb⟩ := (hLf y hy).2
    obtain ⟨a', ha'⟩ := (hhat x hx).2
    obtain ⟨b', hb'⟩ := (hhat y hy).2
    have hne' : hat y ≠ hat x := by
      intro h
      have := (RTree.Q_path_iff (E := E₁) e (hLf x hx).1 (hLf y hy).1 ha hb).2 ⟨hne, hv⟩
      -- distinct leaves of `R₂` are needed for the second path
      obtain ⟨u, cL, cR, i, j, h1, h2, h3, h4, -, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := hv'
      · rw [h] at k1
        have := RTree.sibling h1 h2 (RTree.labRel_anc k1) (RTree.labRel_anc k2)
        subst this; exact h4 h3
      · rw [h] at k2
        have := RTree.sibling h1 h2 (RTree.labRel_anc k1) (RTree.labRel_anc k2)
        subst this; exact h4 h3
    exact ⟨x, y, a, a', b, b', hx, hy, ha, ha', hb, hb',
      (RTree.Q_path_iff e (hLf x hx).1 (hLf y hy).1 ha hb).2 ⟨hne, hv⟩,
      (RTree.Q_path_iff (!e) (hhat y hy).1 (hhat x hx).1 hb' ha').2 ⟨hne', hv'⟩⟩

/-- **Claim 6.6.** Suppose the encoding on `R₁` defines the graph `Adj` on the leaves `Lf`.  Then
neither comparison graph has a closed walk with exactly one marked arc if and only if the
encoding on `R₂` defines the same graph under the identification `x̂ = x`. -/
theorem compare_good_iff (R₁ : RTree N₁) (R₂ : RTree N₂) (Adj : N₁ → N₁ → Prop)
    (hLf : ∀ x, Lf x → IsLeafOf R₁.arc x ∧ ∃ a, R₁.arc a x)
    (hhat : ∀ x, Lf x → IsLeafOf R₂.arc (hat x) ∧ ∃ a, R₂.arc a (hat x))
    (hT : ∀ x y, Lf x → Lf y → x ≠ y → ∀ e, AdjVal R₁.arc E₁ x y e ↔ (Adj x y ↔ e = true)) :
    (∀ e, ¬ ∃ ω, MGraph.walk (Carc R₁.arc E₁ R₂.arc E₂ Lf hat e) (ω, 0) (ω, 1)) ↔
      ∀ x y, Lf x → Lf y → x ≠ y → ∀ e, AdjVal R₂.arc E₂ (hat x) (hat y) e →
        (Adj x y ↔ e = true) := by
  constructor
  · intro h x y hx hy hne e₂ hv
    by_contra hc
    apply h (!e₂)
    rw [compare_bad_iff_adj R₁ R₂ hLf hhat]
    refine ⟨x, y, hx, hy, hne, (hT x y hx hy hne _).2 ?_, ?_⟩
    · cases e₂ <;> simp_all
    · rw [Bool.not_not, adjVal_symm]; exact hv
  · intro h e hbad
    rw [compare_bad_iff_adj R₁ R₂ hLf hhat] at hbad
    obtain ⟨x, y, hx, hy, hne, hv, hv'⟩ := hbad
    have h1 := (hT x y hx hy hne e).1 hv
    have h2 := h x y hx hy hne (!e) ((adjVal_symm _ _).1 hv')
    cases e <;> simp_all

end CwApprox
