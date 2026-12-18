import CwApprox.Imports

/-!
# Walks with marked arcs (Claim 6.7, the graph-theoretic core)

A *marked digraph* `A : MGraph Ω` has arcs `A u v j` from `u` to `v` carrying `j` marks
(`j = 0` for an ordinary arc, `j = 1` for a marked arc).  Walks that use at most one marked arc
are walks in the *layered graph* on `Ω × {0, 1}`: an arc with `j` marks leads from `(u, i)` to
`(v, i + j)`.  Thus `walk A (u, 0) (v, j)` with `j ≤ 1` says that there is a directed walk from
`u` to `v` using exactly `j` marked arcs (walks of length zero are allowed), and a closed walk
with exactly one marked arc through `u` is `walk A (u, 0) (u, 1)`.

The main results are the two statements in the proof of Claim 6.7.  The vertex set `J` of a
graph `J_t` is split into the boundary `B₀ = B_t` and the vertex sets `Jc s = J_s` of the child
graphs, with boundaries `Bc s = B_s`.  Every arc of `J_t` either lies in a child graph or has an
end in `B_t` and both ends in `B = B_t ∪ ⋃ B_s`.  The auxiliary graph `L` on `B` has the arcs of
the child relations `Reach_{s, j}` and the arcs of `J_t` meeting `B_t`.
* `split_walk_iff`: for `u, v ∈ B`, walks in `J_t` from `u` to `v` with exactly `j` marked arcs
  correspond to walks in `L`;
* `split_bad_iff`: if no child graph has a closed walk with exactly one marked arc, then `J_t`
  has one if and only if `(u, 1)` is reachable from `(u, 0)` in `L` for some `u ∈ B`.
-/

open Relation

namespace CwApprox

/-- A digraph with marked arcs: `A u v j` is an arc from `u` to `v` carrying `j` marks. -/
abbrev MGraph (Ω : Type*) := Ω → Ω → ℕ → Prop

namespace MGraph

variable {Ω : Type*}

/-- One step of the layered graph on `Ω × {0, 1}`. -/
def lstep (A : MGraph Ω) (x y : Ω × ℕ) : Prop := ∃ j, A x.1 y.1 j ∧ y.2 = x.2 + j ∧ y.2 ≤ 1

/-- Walks in the layered graph. -/
def walk (A : MGraph Ω) : Ω × ℕ → Ω × ℕ → Prop := ReflTransGen (lstep A)

/-- The subgraph induced by `S`. -/
def restrict (A : MGraph Ω) (S : Set Ω) : MGraph Ω := fun u v j => u ∈ S ∧ v ∈ S ∧ A u v j

lemma walk_mono {A A' : MGraph Ω} (h : ∀ u v j, A u v j → A' u v j) {x y : Ω × ℕ}
    (hw : walk A x y) : walk A' x y :=
  ReflTransGen.mono (fun _ _ ⟨j, hj, h1, h2⟩ => ⟨j, h _ _ _ hj, h1, h2⟩) _ _ hw

lemma walk_single {A : MGraph Ω} {u v : Ω} {i j : ℕ} (h : A u v j) (hb : i + j ≤ 1) :
    walk A (u, i) (v, i + j) :=
  ReflTransGen.single ⟨j, h, rfl, hb⟩

lemma walk_le {A : MGraph Ω} {x y : Ω × ℕ} (h : walk A x y) : x.2 ≤ y.2 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨j, -, h1, -⟩ := hs; omega

lemma walk_bound {A : MGraph Ω} {x y : Ω × ℕ} (h : walk A x y) (hx : x.2 ≤ 1) : y.2 ≤ 1 := by
  rcases ReflTransGen.cases_tail h with rfl | ⟨z, -, ⟨j, -, h1, h2⟩⟩
  · exact hx
  · exact h2

/-- Walks can be moved between the layers. -/
lemma walk_shift {A : MGraph Ω} {x y : Ω × ℕ} (h : walk A x y) :
    ∀ i', i' + (y.2 - x.2) ≤ 1 → walk A (x.1, i') (y.1, i' + (y.2 - x.2)) := by
  induction h with
  | refl => intro i' _; simp only [Nat.sub_self, Nat.add_zero]; exact ReflTransGen.refl
  | @tail z y hxz hzy ih =>
    intro i' hb
    obtain ⟨j, hA, h1, h2⟩ := hzy
    have hle := walk_le hxz
    have e : y.2 - x.2 = (z.2 - x.2) + j := by omega
    have h' := ih i' (by omega)
    refine ReflTransGen.tail h' ⟨j, hA, ?_, ?_⟩ <;> simp only <;> omega

lemma walk_shift' {A : MGraph Ω} {u v : Ω} {i k : ℕ} (h : walk A (u, i) (v, k)) {i' : ℕ}
    (hb : i' + (k - i) ≤ 1) : walk A (u, i') (v, i' + (k - i)) :=
  walk_shift h i' hb

/-- A walk from layer `i` to layer `k` gives a walk from layer `0` to layer `k - i`. -/
lemma walk_down {A : MGraph Ω} {u v : Ω} {i k : ℕ} (h : walk A (u, i) (v, k)) (hk : k ≤ 1) :
    walk A (u, 0) (v, k - i) := by
  have := walk_shift' h (i' := 0) (by omega)
  simpa using this

lemma walk_restrict_mem {A : MGraph Ω} {S : Set Ω} {x y : Ω × ℕ}
    (h : walk (A.restrict S) x y) (hx : x.1 ∈ S) : y.1 ∈ S := by
  rcases ReflTransGen.cases_tail h with rfl | ⟨z, -, ⟨j, ⟨-, hy, -⟩, -, -⟩⟩
  · exact hx
  · exact hy

lemma walk_restrict_mono {A : MGraph Ω} {S S' : Set Ω} (hS : S ⊆ S') {x y : Ω × ℕ}
    (h : walk (A.restrict S) x y) : walk (A.restrict S') x y :=
  walk_mono (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨hS h1, hS h2, h3⟩) h

/-! ### Splitting a graph along a tree node -/

section Split

variable {ι : Type*} (A : MGraph Ω) (J B₀ : Set Ω) (Jc Bc : ι → Set Ω)

/-- The structural hypotheses of Claim 6.7: `J = J_t` is the union of the boundary `B₀ = B_t`
and the child graphs `Jc s = J_s` with boundaries `Bc s = B_s`; every arc of `J_t` lies in a
child graph or meets `B_t` and has both ends in `B`. -/
structure SplitHyp : Prop where
  B₀_sub : B₀ ⊆ J
  Jc_sub : ∀ s, Jc s ⊆ J
  Bc_sub : ∀ s, Bc s ⊆ Jc s
  cover : ∀ u ∈ J, u ∈ B₀ ∨ ∃ s, u ∈ Jc s
  disj₀ : ∀ s, ∀ u ∈ Jc s, u ∉ B₀
  disj : ∀ s s', ∀ u ∈ Jc s, u ∈ Jc s' → s = s'
  arc : ∀ u v j, A u v j → u ∈ J → v ∈ J → (∃ s, u ∈ Jc s ∧ v ∈ Jc s) ∨
    ((u ∈ B₀ ∨ v ∈ B₀) ∧ (u ∈ B₀ ∨ ∃ s, u ∈ Bc s) ∧ (v ∈ B₀ ∨ ∃ s, v ∈ Bc s))

/-- The boundary set `B = B_t ∪ ⋃ B_s`. -/
def bset : Set Ω := {u | u ∈ B₀ ∨ ∃ s, u ∈ Bc s}

/-- The child relation `Reach_{s, j}`. -/
def childReach (s : ι) (u v : Ω) (j : ℕ) : Prop :=
  u ∈ Bc s ∧ v ∈ Bc s ∧ walk (A.restrict (Jc s)) (u, 0) (v, j)

/-- The arcs of `J_t` meeting `B_t`. -/
def locArcs : MGraph Ω := fun u v j => A.restrict J u v j ∧ (u ∈ B₀ ∨ v ∈ B₀)

/-- The auxiliary graph `L` of Claim 6.7, built from child relations `R` and local arcs `loc`. -/
def auxL (R : ι → Ω → Ω → ℕ → Prop) (loc : MGraph Ω) : MGraph Ω :=
  fun u v j => (∃ s, R s u v j) ∨ loc u v j

variable {A J B₀ Jc Bc}

lemma SplitHyp.mem_Bc (h : SplitHyp A J B₀ Jc Bc) {s : ι} {u : Ω} (hu : u ∈ Jc s)
    (hB : u ∈ bset B₀ Bc) : u ∈ Bc s := by
  rcases hB with h0 | ⟨s', hs'⟩
  · exact absurd h0 (h.disj₀ s u hu)
  · rwa [h.disj s' s u (h.Bc_sub s' hs') hu] at hs'

/-- Claim 6.7: walks between vertices of `B` correspond to walks in `L`. -/
theorem split_walk_iff (h : SplitHyp A J B₀ Jc Bc) {u v : Ω} (hu : u ∈ bset B₀ Bc)
    (hv : v ∈ bset B₀ Bc) (j : ℕ) :
    walk (A.restrict J) (u, 0) (v, j) ↔
      walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) (v, j) := by
  constructor
  · intro hw
    -- the invariant along the walk
    let Inv : Ω × ℕ → Prop := fun y =>
      (y.1 ∈ bset B₀ Bc ∧ walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) y) ∨
      (∃ s, ∃ w ∈ Bc s, ∃ i, walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) (w, i) ∧
        walk (A.restrict (Jc s)) (w, i) y ∧ y.1 ∈ Jc s)
    -- closing a child segment at a vertex of `B_s`
    have close : ∀ s, ∀ w ∈ Bc s, ∀ i, ∀ y : Ω × ℕ,
        walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) (w, i) →
        walk (A.restrict (Jc s)) (w, i) y → y.1 ∈ Bc s → y.2 ≤ 1 →
        walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) y := by
      intro s w hw i y hL hJ hyB hy1
      have hle : i ≤ y.2 := walk_le hJ
      have hd := walk_down (u := w) (v := y.1) (i := i) (k := y.2) hJ hy1
      refine ReflTransGen.tail hL ⟨y.2 - i, Or.inl ⟨s, hw, hyB, hd⟩, ?_, hy1⟩
      simp only; omega
    have key : ∀ y, walk (A.restrict J) (u, 0) y → Inv y := by
      intro y hy
      induction hy with
      | refl => exact Or.inl ⟨hu, ReflTransGen.refl⟩
      | @tail a a' hua haa' ih =>
        obtain ⟨jj, ⟨haJ, ha'J, hA⟩, e1, e2⟩ := haa'
        have hb : a.2 ≤ 1 := walk_bound hua (by simp)
        rcases ih with ⟨haB, haL⟩ | ⟨s, w, hw, i, hL, hJ, haJs⟩
        · rcases h.arc _ _ _ hA haJ ha'J with ⟨s, has, ha's⟩ | ⟨h0, -, h2⟩
          · have haBs := h.mem_Bc has haB
            refine Or.inr ⟨s, a.1, haBs, a.2, haL, ReflTransGen.single ⟨jj, ⟨has, ha's, hA⟩, e1, e2⟩,
              ha's⟩
          · refine Or.inl ⟨h2, ReflTransGen.tail haL ⟨jj, Or.inr ⟨⟨haJ, ha'J, hA⟩, h0⟩, e1, e2⟩⟩
        · rcases h.arc _ _ _ hA haJ ha'J with ⟨s', has', ha's'⟩ | ⟨h0, h1, h2⟩
          · have := h.disj s s' a.1 haJs has'
            subst this
            exact Or.inr ⟨s, w, hw, i, hL, ReflTransGen.tail hJ ⟨jj, ⟨haJs, ha's', hA⟩, e1, e2⟩, ha's'⟩
          · have haB : a.1 ∈ bset B₀ Bc := h1
            have haBs := h.mem_Bc haJs haB
            have hLa := close s w hw i a hL hJ haBs hb
            exact Or.inl ⟨h2, ReflTransGen.tail hLa ⟨jj, Or.inr ⟨⟨haJ, ha'J, hA⟩, h0⟩, e1, e2⟩⟩
    rcases key _ hw with ⟨-, hL⟩ | ⟨s, w, hw', i, hL, hJ, hvJ⟩
    · exact hL
    · exact close s w hw' i (v, j) hL hJ (h.mem_Bc hvJ hv) (walk_bound hJ (walk_bound
        (by exact hL) (by simp)))
  · intro hw
    have key : ∀ x y, walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) x y →
        walk (A.restrict J) x y := by
      intro x y hxy
      induction hxy with
      | refl => exact ReflTransGen.refl
      | @tail a a' _ haa' ih =>
        obtain ⟨jj, hL, e1, e2⟩ := haa'
        rcases hL with ⟨s, -, -, hc⟩ | ⟨hl, -⟩
        · have := walk_shift' hc (i' := a.2) (by simp; omega)
          simp only [Nat.sub_zero] at this
          have hJ := walk_restrict_mono (h.Jc_sub s) this
          have e : a' = (a'.1, a.2 + jj) := by ext <;> simp [e1]
          rw [e]
          exact ih.trans hJ
        · exact ReflTransGen.tail ih ⟨jj, hl, e1, e2⟩
    exact key _ _ hw

/-- Claim 6.7: if no child graph has a closed walk with exactly one marked arc, then the closed
walks of `J_t` with exactly one marked arc are detected in `L` at a vertex of `B`. -/
theorem split_bad_iff (h : SplitHyp A J B₀ Jc Bc)
    (hgood : ∀ s, ∀ u ∈ Jc s, ¬ walk (A.restrict (Jc s)) (u, 0) (u, 1)) :
    (∃ u ∈ J, walk (A.restrict J) (u, 0) (u, 1)) ↔
      ∃ u ∈ bset B₀ Bc, walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (u, 0) (u, 1) := by
  constructor
  · rintro ⟨u, huJ, hw⟩
    suffices ∃ w ∈ bset B₀ Bc, walk (A.restrict J) (w, 0) (w, 1) by
      obtain ⟨w, hwB, hw'⟩ := this
      exact ⟨w, hwB, (split_walk_iff h hwB hwB 1).1 hw'⟩
    rcases h.cover u huJ with hu0 | ⟨s, hus⟩
    · exact ⟨u, Or.inl hu0, hw⟩
    · let Inv : Ω × ℕ → Prop := fun y =>
        (y.1 ∈ Jc s ∧ walk (A.restrict (Jc s)) (u, 0) y) ∨
        (∃ w ∈ bset B₀ Bc, ∃ i, walk (A.restrict J) (u, 0) (w, i) ∧ walk (A.restrict J) (w, i) y)
      have key : ∀ y, walk (A.restrict J) (u, 0) y → Inv y := by
        intro y hy
        induction hy with
        | refl => exact Or.inl ⟨hus, ReflTransGen.refl⟩
        | @tail a a' hua haa' ih =>
          rcases ih with ⟨has, hJs⟩ | ⟨w, hwB, i, h1, h2⟩
          · obtain ⟨jj, ⟨haJ, ha'J, hA⟩, e1, e2⟩ := haa'
            by_cases ha's : a'.1 ∈ Jc s
            · exact Or.inl ⟨ha's, ReflTransGen.tail hJs ⟨jj, ⟨has, ha's, hA⟩, e1, e2⟩⟩
            · rcases h.arc _ _ _ hA haJ ha'J with ⟨s', has', ha's'⟩ | ⟨-, h1, -⟩
              · rw [h.disj s s' a.1 has has'] at ha's
                exact absurd ha's' ha's
              · refine Or.inr ⟨a.1, h1, a.2, hua, ReflTransGen.single ⟨jj, ⟨haJ, ha'J, hA⟩, e1, e2⟩⟩
          · exact Or.inr ⟨w, hwB, i, h1, ReflTransGen.tail h2 haa'⟩
      rcases key _ hw with ⟨-, hJs⟩ | ⟨w, hwB, i, h1, h2⟩
      · exact absurd hJs (hgood s u hus)
      · refine ⟨w, hwB, ?_⟩
        have hi : i ≤ 1 := walk_bound h1 (by simp)
        have a1 := walk_shift' h2 (i' := 0) (by omega)
        have a2 := walk_shift' h1 (i' := 1 - i) (by omega)
        simp only [Nat.zero_add, Nat.sub_zero] at a1 a2
        have e : 1 - i + i = 1 := by omega
        rw [e] at a2
        exact a1.trans a2
  · rintro ⟨u, hu, hw⟩
    refine ⟨u, ?_, (split_walk_iff h hu hu 1).2 hw⟩
    rcases hu with hu | ⟨s, hs⟩
    · exact h.B₀_sub hu
    · exact h.Jc_sub s (h.Bc_sub s hs)

end Split

end MGraph

end CwApprox
