import CwApprox.Walks

/-!
# Encodings on rooted trees and the graphs `Q_e(R)` (Claim 6.5)

A rooted tree is given by its arcs `arc u v` (from a node to a child).  For the structural
lemmas we use an `RTree`: every node has at most one parent and a depth function increases by
one along each arc.  Both the input layout `T` and the port graph `H` will be instances.

An encoding `E` on a tree stores a label `lab x` at every leaf, a map `φ u c` at the incidence of
the arc `u → c` at `u` (from the labels at the child to the labels at `u`), a left/right order
`left u c` of the children of binary nodes, and an adjacency table `M u` at each binary node.
For a port (a node with one child) the map is the identity; this is part of the encoding.

`LabRel u x i` says that the leaf `x` lies below `u` and has label `i` at `u` (the composition of
the maps along the path from `x` up to `u`, applied to the leaf label).  `AdjVal x y e` says that
the encoding assigns the adjacency value `e` to the pair `x, y`: at a binary node `u` with left
child `cL` and right child `cR`, one of `x, y` lies below `cL` with label `i`, the other lies below
`cR` with label `j`, and `M u i j = e`.

The graph `Q_e` has a vertex `(a, o, i, d)` for each incidence `(a, o)` (at `a`, of the arc
joining `a` and `o`), each label `i` and each direction `d` (`true` for `↑`, `false` for `↓`).
Its arcs are exactly those of the paper.  `s(x) = (x, px, lab x, ↑)` and
`t(x) = (x, px, lab x, ↓)` for a leaf `x` with parent `px`.
-/

open Relation

namespace CwApprox

/-- A rooted forest: every node has at most one parent, and the depth increases by one along
each arc. -/
structure RTree (N : Type*) where
  arc : N → N → Prop
  depth : N → ℕ
  depth_arc : ∀ {u v}, arc u v → depth v = depth u + 1
  in_unique : ∀ {u u' v}, arc u v → arc u' v → u = u'

/-- An encoding on a tree with labels in `Λ`. -/
structure Enc (N Λ : Type*) where
  lab : N → Λ
  φ : N → N → Λ → Λ
  left : N → N → Prop
  M : N → Λ → Λ → Bool

section Defs

variable {N Λ : Type*} (arc : N → N → Prop) (E : Enc N Λ)

/-- A leaf: a node without children. -/
def IsLeafOf (x : N) : Prop := ∀ c, ¬ arc x c

/-- `LabRel u x i`: the leaf `x` lies below `u` and has label `i` at `u`. -/
inductive LabRel : N → N → Λ → Prop
  | base {x : N} : IsLeafOf arc x → LabRel x x (E.lab x)
  | step {v c x : N} {i : Λ} : arc v c → LabRel c x i → LabRel v x (E.φ v c i)

/-- The adjacency value assigned to the pair `x, y` by the encoding. -/
def AdjVal (x y : N) (e : Bool) : Prop :=
  ∃ u cL cR i j, arc u cL ∧ arc u cR ∧ E.left u cL ∧ ¬ E.left u cR ∧ E.M u i j = e ∧
    ((LabRel arc E cL x i ∧ LabRel arc E cR y j) ∨ (LabRel arc E cL y i ∧ LabRel arc E cR x j))

/-- The arcs of `Q_e`. -/
inductive Qarc (e : Bool) : N × N × Λ × Bool → N × N × Λ × Bool → Prop
  | up1 {u v : N} {i : Λ} : arc u v → Qarc e (v, u, i, true) (u, v, i, true)
  | dn1 {u v : N} {i : Λ} : arc u v → Qarc e (u, v, i, false) (v, u, i, false)
  | up2 {a u c : N} {i : Λ} : arc a u → arc u c → Qarc e (u, c, i, true) (u, a, E.φ u c i, true)
  | dn2 {a u c : N} {i : Λ} : arc a u → arc u c →
      Qarc e (u, a, E.φ u c i, false) (u, c, i, false)
  | tL {u cL cR : N} {i j : Λ} : arc u cL → arc u cR → E.left u cL → ¬ E.left u cR →
      E.M u i j = e → Qarc e (u, cL, i, true) (u, cR, j, false)
  | tR {u cL cR : N} {i j : Λ} : arc u cL → arc u cR → E.left u cL → ¬ E.left u cR →
      E.M u i j = e → Qarc e (u, cR, j, true) (u, cL, i, false)

lemma adjVal_symm {x y : N} {e : Bool} : AdjVal arc E x y e ↔ AdjVal arc E y x e := by
  unfold AdjVal
  constructor <;>
  · rintro ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, h | h⟩
    · exact ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inr h⟩
    · exact ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inl h⟩

end Defs

namespace RTree

variable {N Λ : Type*} {R : RTree N}

/-- `R.anc u v`: `u` is an ancestor of `v` or equal to it. -/
def anc (R : RTree N) : N → N → Prop := ReflTransGen R.arc

lemma anc_depth {u v : N} (h : R.anc u v) : R.depth u ≤ R.depth v := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => rw [R.depth_arc h]; omega

lemma anc_eq_of_depth {u v : N} (h : R.anc u v) (hd : R.depth v ≤ R.depth u) : u = v := by
  rcases ReflTransGen.cases_tail h with rfl | ⟨w, huw, hwv⟩
  · rfl
  · have := anc_depth huw; rw [R.depth_arc hwv] at hd; omega

lemma not_arc_symm {u v : N} (h : R.arc u v) : ¬ R.arc v u := by
  intro h'; have := R.depth_arc h; have := R.depth_arc h'; omega

lemma not_arc_self {u : N} : ¬ R.arc u u := by
  intro h; have := R.depth_arc h; omega

lemma anc_total {a a' x : N} (h : R.anc a x) (h' : R.anc a' x) : R.anc a a' ∨ R.anc a' a := by
  induction h generalizing a' with
  | refl => exact Or.inr h'
  | @tail y x hay hyx ih =>
    rcases ReflTransGen.cases_tail h' with rfl | ⟨y', ha'y', hy'x⟩
    · exact Or.inl (ReflTransGen.tail hay hyx)
    · rw [R.in_unique hy'x hyx] at ha'y'
      exact ih ha'y'

lemma sibling {u c c' x : N} (hc : R.arc u c) (hc' : R.arc u c') (h : R.anc c x)
    (h' : R.anc c' x) : c = c' := by
  rcases anc_total h h' with h1 | h1
  · exact anc_eq_of_depth h1 (by rw [R.depth_arc hc, R.depth_arc hc'])
  · exact (anc_eq_of_depth h1 (by rw [R.depth_arc hc, R.depth_arc hc'])).symm

lemma anc_cases {u x : N} (h : R.anc u x) : u = x ∨ ∃ c, R.arc u c ∧ R.anc c x := by
  rcases ReflTransGen.cases_head h with rfl | ⟨c, huc, hcx⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, huc, hcx⟩

lemma anc_of_arc {u v : N} (h : R.arc u v) : R.anc u v := ReflTransGen.single h

lemma anc_trans {u v w : N} (h : R.anc u v) (h' : R.anc v w) : R.anc u w :=
  ReflTransGen.trans h h'

/-- An ancestor of `v` other than `v` is an ancestor of its parent. -/
lemma anc_par {u p v : N} (h : R.anc u v) (hp : R.arc p v) (hne : u ≠ v) : R.anc u p := by
  rcases ReflTransGen.cases_tail h with rfl | ⟨w, huw, hwv⟩
  · exact absurd rfl hne
  · rwa [R.in_unique hp hwv]

variable {E : Enc N Λ}

lemma labRel_anc {v x : N} {i : Λ} (h : LabRel R.arc E v x i) : R.anc v x := by
  induction h with
  | base _ => exact ReflTransGen.refl
  | step hvc _ ih => exact ReflTransGen.head hvc ih

lemma labRel_leaf {v x : N} {i : Λ} (h : LabRel R.arc E v x i) : IsLeafOf R.arc x := by
  induction h with
  | base hx => exact hx
  | step _ _ ih => exact ih

lemma labRel_inv {E : Enc N Λ} {arc : N → N → Prop} {v x : N} {i : Λ}
    (h : LabRel arc E v x i) (hv : ¬ IsLeafOf arc v) :
    ∃ c i', arc v c ∧ LabRel arc E c x i' ∧ i = E.φ v c i' := by
  cases h with
  | base hl => exact absurd hl hv
  | step hvc hc => exact ⟨_, _, hvc, hc, rfl⟩

/-- Labels are well defined. -/
lemma labRel_unique {v x : N} {i i' : Λ} (h : LabRel R.arc E v x i)
    (h' : LabRel R.arc E v x i') : i = i' := by
  induction h generalizing i' with
  | base hx =>
    cases h' with
    | base _ => rfl
    | step hvc _ => exact absurd hvc (hx _)
  | @step v c x i hvc hc ih =>
    cases h' with
    | base hx => exact absurd hvc (hx _)
    | @step _ c' _ i'' hvc' hc' =>
      have := sibling hvc hvc' (labRel_anc hc) (labRel_anc hc')
      subst this
      rw [ih hc']

/-- Every leaf below `v` has a label at `v`. -/
lemma labRel_exists {v x : N} (h : R.anc v x) (hx : IsLeafOf R.arc x) :
    ∃ i, LabRel R.arc E v x i := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨_, LabRel.base hx⟩
  | head hvc _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨_, LabRel.step hvc hi⟩

/-! ### Claim 6.5 -/

section Claim65

variable (e : Bool)

/-- The ascent from `s(x)`. -/
lemma Q_ascent {x px : N} (hpx : R.arc px x) {v : N} {i : Λ} (h : LabRel R.arc E v x i) :
    ∀ {u : N}, R.arc u v → ReflTransGen (Qarc R.arc E e) (x, px, E.lab x, true) (u, v, i, true) := by
  induction h with
  | base _ =>
    intro u hu
    rw [R.in_unique hu hpx]
    exact ReflTransGen.single (Qarc.up1 hpx)
  | @step v c _ i hvc _ ih =>
    intro u huv
    exact ((ih hpx hvc).tail (Qarc.up2 huv hvc)).tail (Qarc.up1 huv)

/-- The descent to `t(y)`. -/
lemma Q_descent {y py : N} (hpy : R.arc py y) {v : N} {j : Λ} (h : LabRel R.arc E v y j) :
    ∀ {u : N}, R.arc u v → ReflTransGen (Qarc R.arc E e) (u, v, j, false) (y, py, E.lab y, false) := by
  induction h with
  | base _ =>
    intro u hu
    rw [R.in_unique hu hpy]
    exact ReflTransGen.single (Qarc.dn1 hpy)
  | @step v c _ i hvc _ ih =>
    intro u huv
    exact ReflTransGen.head (Qarc.dn1 huv) (ReflTransGen.head (Qarc.dn2 huv hvc) (ih hpy hvc))

/-- The invariant of the walks starting at `s(x)`. -/
def QInv (x : N) : N × N × Λ × Bool → Prop
  | (a, o, i, true) => (R.arc o a → LabRel R.arc E a x i) ∧ (R.arc a o → LabRel R.arc E o x i)
  | (a, o, i, false) => ∃ u cL cR i' j', R.arc u cL ∧ R.arc u cR ∧ E.left u cL ∧
      ¬ E.left u cR ∧ E.M u i' j' = e ∧
      ((LabRel R.arc E cL x i' ∧ ReflTransGen (Qarc R.arc E e) (u, cR, j', false) (a, o, i, false)) ∨
       (LabRel R.arc E cR x j' ∧ ReflTransGen (Qarc R.arc E e) (u, cL, i', false) (a, o, i, false)))

/-- The invariant of the walks ending at `t(y)`. -/
def QInvD (y : N) : N × N × Λ × Bool → Prop
  | (_, _, _, true) => True
  | (a, o, i, false) => (R.arc o a → LabRel R.arc E a y i) ∧ (R.arc a o → LabRel R.arc E o y i)

lemma QInvD_of_path {y py : N} (hy : IsLeafOf R.arc y) (_hpy : R.arc py y)
    {q : N × N × Λ × Bool} (h : ReflTransGen (Qarc R.arc E e) q (y, py, E.lab y, false)) :
    QInvD (R := R) (E := E) y q := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨fun _ => LabRel.base hy, fun h => absurd h (hy _)⟩
  | head hq _ ih =>
    cases hq with
    | up1 _ => trivial
    | up2 _ _ => trivial
    | tL _ _ _ _ _ => trivial
    | tR _ _ _ _ _ => trivial
    | dn1 huv =>
      obtain ⟨h1, h2⟩ := ih
      exact ⟨h2, h1⟩
    | dn2 hau huc =>
      obtain ⟨-, h2⟩ := ih
      exact ⟨fun _ => LabRel.step huc (h2 huc), fun h => absurd h (not_arc_symm hau)⟩

lemma QInv_of_path {x px : N} (hx : IsLeafOf R.arc x) (_hpx : R.arc px x)
    {q : N × N × Λ × Bool} (h : ReflTransGen (Qarc R.arc E e) (x, px, E.lab x, true) q) :
    QInv (R := R) (E := E) e x q := by
  induction h with
  | refl => exact ⟨fun _ => LabRel.base hx, fun h => absurd h (hx _)⟩
  | @tail q q' _ hq ih =>
    cases hq with
    | @up1 u v i huv =>
      obtain ⟨h1, -⟩ := ih
      exact ⟨fun h => absurd h (not_arc_symm huv), fun _ => h1 huv⟩
    | @up2 a u c i hau huc =>
      obtain ⟨-, h2⟩ := ih
      exact ⟨fun _ => LabRel.step huc (h2 huc), fun h => absurd h (not_arc_symm hau)⟩
    | @tL u cL cR i j h1 h2 h3 h4 h5 =>
      obtain ⟨-, k⟩ := ih
      exact ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inl ⟨k h1, ReflTransGen.refl⟩⟩
    | @tR u cL cR i j h1 h2 h3 h4 h5 =>
      obtain ⟨-, k⟩ := ih
      exact ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inr ⟨k h2, ReflTransGen.refl⟩⟩
    | @dn1 u v i huv =>
      obtain ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := ih
      · exact ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, Or.inl ⟨k1, k2.tail (Qarc.dn1 huv)⟩⟩
      · exact ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, Or.inr ⟨k1, k2.tail (Qarc.dn1 huv)⟩⟩
    | @dn2 a u c i hau huc =>
      obtain ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := ih
      · exact ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, Or.inl ⟨k1, k2.tail (Qarc.dn2 hau huc)⟩⟩
      · exact ⟨u', cL, cR, i', j', h1, h2, h3, h4, h5, Or.inr ⟨k1, k2.tail (Qarc.dn2 hau huc)⟩⟩

/-- **Claim 6.5.** For leaves `x, y` of `R`, there is a directed path from `s(x)` to `t(y)` in
`Q_e(R)` if and only if `x ≠ y` and the encoding assigns the adjacency value `e` to `x, y`. -/
theorem Q_path_iff {x y px py : N} (hx : IsLeafOf R.arc x) (hy : IsLeafOf R.arc y)
    (hpx : R.arc px x) (hpy : R.arc py y) :
    ReflTransGen (Qarc R.arc E e) (x, px, E.lab x, true) (y, py, E.lab y, false) ↔
      x ≠ y ∧ AdjVal R.arc E x y e := by
  constructor
  · intro h
    obtain ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := QInv_of_path e hx hpx h
    · have d := QInvD_of_path e hy hpy k2
      have hyj : LabRel R.arc E cR y j := d.2 h2
      refine ⟨fun hxy => ?_, u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inl ⟨k1, hyj⟩⟩
      subst hxy
      have := sibling h1 h2 (labRel_anc k1) (labRel_anc hyj)
      subst this
      exact h4 h3
    · have d := QInvD_of_path e hy hpy k2
      have hyi : LabRel R.arc E cL y i := d.2 h1
      refine ⟨fun hxy => ?_, u, cL, cR, i, j, h1, h2, h3, h4, h5, Or.inr ⟨hyi, k1⟩⟩
      subst hxy
      have := sibling h1 h2 (labRel_anc hyi) (labRel_anc k1)
      subst this
      exact h4 h3
  · rintro ⟨-, u, cL, cR, i, j, h1, h2, h3, h4, h5, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
    · exact ((Q_ascent e hpx k1 h1).tail (Qarc.tL h1 h2 h3 h4 h5)).trans (Q_descent e hpy k2 h2)
    · exact ((Q_ascent e hpx k2 h2).tail (Qarc.tR h1 h2 h3 h4 h5)).trans (Q_descent e hpy k1 h1)

end Claim65

end RTree

end CwApprox
