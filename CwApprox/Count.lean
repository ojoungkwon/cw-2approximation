import CwApprox.Walks

/-!
# Counting components when merging (Claim 6.7, the partition `𝒫_t` and the component count)

For an undirected graph (a symmetric marked digraph without marks) whose arcs join vertices of a
finite set `act`, the components of `J_t` disjoint from `B_t` are those of the child graphs
`J_s` disjoint from `B_s`, together with the classes of the merged partition of
`Z = act ∩ (B_t ∪ ⋃ B_s)` that avoid `B_t` (`split_comps`).
-/

open Finset Relation

namespace CwApprox

namespace MGraph

variable {Ω ι : Type*} [DecidableEq Ω]

/-- Connectivity inside `S` (walks without marks). -/
def conn (A : MGraph Ω) (S : Set Ω) (z z' : Ω) : Prop := walk (A.restrict S) (z, 0) (z', 0)

/-- An undirected graph: symmetric, without marks. -/
structure Undirected (A : MGraph Ω) : Prop where
  symm : ∀ u v j, A u v j → A v u j
  nomark : ∀ u v j, A u v j → j = 0

variable {A : MGraph Ω}

omit [DecidableEq Ω] in
lemma Undirected.restrict (hu : Undirected A) (S : Set Ω) : Undirected (A.restrict S) :=
  ⟨fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, hu.symm _ _ _ h3⟩, fun _ _ _ ⟨_, _, h3⟩ => hu.nomark _ _ _ h3⟩

omit [DecidableEq Ω] in
lemma walk_zero_layer (hu : Undirected A) {x y : Ω × ℕ} (h : walk A x y) : y.2 = x.2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => obtain ⟨j, hA, h1, -⟩ := hs; rw [h1, hu.nomark _ _ _ hA, ih]; rfl

omit [DecidableEq Ω] in
lemma conn_symm (hu : Undirected A) {S : Set Ω} {z z' : Ω} (h : conn A S z z') :
    conn A S z' z := by
  unfold conn walk at *
  have key : ∀ x y : Ω × ℕ, ReflTransGen (lstep (A.restrict S)) x y → x.2 = 0 → y.2 = 0 →
      ReflTransGen (lstep (A.restrict S)) (y.1, 0) (x.1, 0) := by
    intro x y hxy
    induction hxy with
    | refl => intro _ _; exact ReflTransGen.refl
    | @tail b c hab hbc ih =>
      intro hx hc
      obtain ⟨j, ⟨h1, h2, hA⟩, e1, e2⟩ := hbc
      have hj := hu.nomark _ _ _ hA
      have hb : b.2 = 0 := by omega
      exact ReflTransGen.head (b := (b.1, 0))
        (show lstep (A.restrict S) (c.1, 0) (b.1, 0) from
          ⟨0, ⟨h2, h1, by rw [← hj]; exact hu.symm _ _ _ hA⟩, rfl, by norm_num⟩) (ih hx hb)
  exact key _ _ h rfl rfl

omit [DecidableEq Ω] in
lemma conn_trans {S : Set Ω} {z z' z'' : Ω} (h : conn A S z z') (h' : conn A S z' z'') :
    conn A S z z'' := ReflTransGen.trans h h'

/-- The component of `z` among the vertices of `act` inside `S`. -/
noncomputable def cls (A : MGraph Ω) (act : Finset Ω) (S : Set Ω) (z : Ω) : Finset Ω :=
  open Classical in (act.filter (· ∈ S)).filter (conn A S z)

open Classical in
/-- The number of components of the graph on `act ∩ S` that avoid `W`. -/
noncomputable def compsOf (A : MGraph Ω) (act : Finset Ω) (S W : Set Ω) : ℕ :=
  (((act.filter (· ∈ S)).image (cls A act S)).filter fun C => ∀ y ∈ C, y ∉ W).card

omit [DecidableEq Ω] in
lemma mem_cls {act : Finset Ω} {S : Set Ω} {z y : Ω} :
    y ∈ cls A act S z ↔ y ∈ act ∧ y ∈ S ∧ conn A S z y := by
  classical
  simp [cls, and_assoc]

omit [DecidableEq Ω] in
lemma cls_eq (hu : Undirected A) {act : Finset Ω} {S : Set Ω} {z z' : Ω} (h : conn A S z z') :
    cls A act S z = cls A act S z' := by
  ext y
  rw [mem_cls, mem_cls]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, conn_trans (conn_symm hu h) h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, conn_trans h h3⟩⟩

section Split

variable {J B₀ : Set Ω} {Jc Bc : ι → Set Ω}

omit [DecidableEq Ω] in
/-- A walk in `J_t` from a vertex of a child graph whose component there avoids the child's
boundary stays in the child graph. -/
lemma stay_child (hu : Undirected A) (h : SplitHyp A J B₀ Jc Bc) {act : Finset Ω}
    (hact : ∀ u v j, A u v j → u ∈ J → v ∈ J → u ∈ act ∧ v ∈ act) {s : ι} {z : Ω}
    (hz : z ∈ Jc s)
    (hno : ∀ y ∈ act, conn A (Jc s) z y → y ∉ Bc s) {y : Ω} (hy : conn A J z y) :
    conn A (Jc s) z y := by
  unfold conn at *
  have key : ∀ x : Ω × ℕ, walk (A.restrict J) (z, 0) x →
      x.1 ∈ Jc s ∧ walk (A.restrict (Jc s)) (z, 0) x := by
    intro x hx
    induction hx with
    | refl => exact ⟨hz, ReflTransGen.refl⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hbs, hb⟩ := ih
      obtain ⟨j, ⟨h1, h2, hA⟩, e1, e2⟩ := hbc
      rcases h.arc _ _ _ hA h1 h2 with ⟨s', h3, h4⟩ | ⟨-, h3, -⟩
      · have := h.disj s s' _ hbs h3
        subst this
        exact ⟨h4, ReflTransGen.tail hb ⟨j, ⟨hbs, h4, hA⟩, e1, e2⟩⟩
      · exfalso
        have hbB := h.mem_Bc hbs h3
        have hb0 : b.2 = 0 := walk_zero_layer (hu.restrict (Jc s)) hb
        have : b = (b.1, 0) := Prod.ext rfl hb0
        rw [this] at hb
        exact hno b.1 (hact _ _ _ hA h1 h2).1 hb hbB
  exact (key _ hy).2

omit [DecidableEq Ω] in
lemma conn_mem {S : Set Ω} {act : Finset Ω} (hact : ∀ u v j, A u v j → u ∈ act ∧ v ∈ act)
    {z y : Ω} (h : conn A S z y) : y = z ∨ (y ∈ act ∧ y ∈ S) := by
  unfold conn walk at h
  rcases ReflTransGen.cases_tail h with e | ⟨c, -, ⟨j, ⟨-, h2, hA⟩, -, -⟩⟩
  · left; exact congrArg Prod.fst e
  · right; exact ⟨(hact _ _ _ hA).2, h2⟩

omit [DecidableEq Ω] in
lemma self_mem_cls {act : Finset Ω} {S : Set Ω} {z : Ω} (hz : z ∈ act) (hzS : z ∈ S) :
    z ∈ cls A act S z :=
  mem_cls.2 ⟨hz, hzS, ReflTransGen.refl⟩

/-- **Counting components when merging.** -/
theorem split_comps [Fintype ι] (hu : Undirected A) (h : SplitHyp A J B₀ Jc Bc) {act : Finset Ω}
    (hact : ∀ u v j, A u v j → u ∈ J → v ∈ J → u ∈ act ∧ v ∈ act) :
    compsOf A act J B₀ = (∑ s, compsOf A act (Jc s) (Bc s)) +
      (open Classical in ((act.filter (· ∈ bset B₀ Bc)).image (fun z =>
        (act.filter (· ∈ bset B₀ Bc)).filter (fun z' =>
          walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (z, 0) (z', 0)))).filter
        (fun C => ∀ y ∈ C, y ∉ B₀)).card := by
  classical
  have hbJ : ∀ y, y ∈ bset B₀ Bc → y ∈ J := by
    rintro y (hy | ⟨s, hs⟩)
    · exact h.B₀_sub hy
    · exact h.Jc_sub s (h.Bc_sub s hs)
  set classes := ((act.filter (· ∈ J)).image (cls A act J)).filter fun C => ∀ y ∈ C, y ∉ B₀
  set Cs : ι → Finset (Finset Ω) := fun s =>
    ((act.filter (· ∈ Jc s)).image (cls A act (Jc s))).filter fun C => ∀ y ∈ C, y ∉ Bc s
  set Zf := act.filter (· ∈ bset B₀ Bc)
  set clsZ : Ω → Finset Ω := fun z => Zf.filter fun z' =>
    walk (auxL (childReach A Jc Bc) (locArcs A J B₀)) (z, 0) (z', 0)
  set Q := (Zf.image clsZ).filter fun C => ∀ y ∈ C, y ∉ B₀
  -- the child classes are classes of `J_t`
  have hchild : ∀ s z, z ∈ act → z ∈ Jc s →
      (∀ y ∈ act, conn A (Jc s) z y → y ∉ Bc s) → cls A act J z = cls A act (Jc s) z := by
    intro s z hz hzs hno
    ext y
    rw [mem_cls, mem_cls]
    constructor
    · rintro ⟨h1, -, h3⟩
      have h4 := stay_child hu h hact hzs hno h3
      exact ⟨h1, walk_restrict_mem h4 hzs, h4⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h.Jc_sub s h2, walk_restrict_mono (h.Jc_sub s) h3⟩
  set P1 := classes.filter fun C => ∀ y ∈ C, y ∉ bset B₀ Bc
  set P2 := classes.filter fun C => ¬ ∀ y ∈ C, y ∉ bset B₀ Bc
  have hP1 : P1 = Finset.univ.biUnion Cs := by
    ext C
    simp only [P1, classes, Cs, mem_filter, mem_image, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨z, ⟨hz, hzJ⟩, rfl⟩, hB⟩, hb⟩
      have hzb : z ∉ bset B₀ Bc := hb z (self_mem_cls hz hzJ)
      obtain ⟨s, hzs⟩ := (h.cover z hzJ).resolve_left (fun h0 => hzb (Or.inl h0))
      have hno : ∀ y ∈ act, conn A (Jc s) z y → y ∉ Bc s := by
        intro y hy hc hyB
        exact hb y (mem_cls.2 ⟨hy, h.Jc_sub s (h.Bc_sub s hyB),
          walk_restrict_mono (h.Jc_sub s) hc⟩) (Or.inr ⟨s, hyB⟩)
      refine ⟨s, ⟨z, ⟨hz, hzs⟩, (hchild s z hz hzs hno).symm⟩, ?_⟩
      intro y hy hyB
      exact hb y hy (Or.inr ⟨s, hyB⟩)
    · rintro ⟨s, ⟨z, ⟨hz, hzs⟩, rfl⟩, hno'⟩
      have hno : ∀ y ∈ act, conn A (Jc s) z y → y ∉ Bc s := fun y hy hc =>
        hno' y (mem_cls.2 ⟨hy, walk_restrict_mem hc hzs, hc⟩)
      rw [← hchild s z hz hzs hno]
      refine ⟨⟨⟨z, ⟨hz, h.Jc_sub s hzs⟩, rfl⟩, fun y hy => ?_⟩, fun y hy hyb => ?_⟩
      · rw [hchild s z hz hzs hno, mem_cls] at hy
        exact h.disj₀ s y hy.2.1
      · rw [hchild s z hz hzs hno, mem_cls] at hy
        exact hno y hy.1 hy.2.2 (h.mem_Bc hy.2.1 hyb)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Cs := by
    intro s _ s' _ hss'
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC hC'
    simp only [Cs, mem_filter, mem_image] at hC hC'
    obtain ⟨⟨z, ⟨hz, hzs⟩, rfl⟩, -⟩ := hC
    obtain ⟨⟨z', ⟨hz', hzs'⟩, he⟩, -⟩ := hC'
    have : z ∈ cls A act (Jc s') z' := he ▸ self_mem_cls hz hzs
    exact hss' (h.disj s s' z hzs (mem_cls.1 this).2.1)
  have hcard1 : P1.card = ∑ s, compsOf A act (Jc s) (Bc s) := by
    rw [hP1, card_biUnion hdisj]
    rfl
  -- the classes meeting `B` correspond to the merged classes
  have hcard2 : P2.card = Q.card := by
    have hμ : ∀ C ∈ P2, ∃ y, y ∈ Zf ∧ C = cls A act J y ∧ C.filter (· ∈ bset B₀ Bc) = clsZ y := by
      intro C hC
      simp only [P2, classes, mem_filter, mem_image, not_forall, not_not] at hC
      obtain ⟨⟨⟨z, ⟨hz, hzJ⟩, rfl⟩, -⟩, y, hy, hyb⟩ := hC
      obtain ⟨hya, hyJ, hzy⟩ := mem_cls.1 hy
      have hcl := cls_eq (act := act) hu hzy
      refine ⟨y, mem_filter.2 ⟨hya, hyb⟩, hcl, ?_⟩
      rw [hcl]
      ext y'
      simp only [clsZ, Zf, mem_filter, mem_cls]
      constructor
      · rintro ⟨⟨h1, -, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, (split_walk_iff h hyb h4 0).1 h3⟩
      · rintro ⟨⟨h1, h4⟩, h3⟩
        exact ⟨⟨h1, hbJ _ h4, (split_walk_iff h hyb h4 0).2 h3⟩, h4⟩
    refine Finset.card_bij (fun C _ => C.filter (· ∈ bset B₀ Bc)) ?_ ?_ ?_
    · intro C hC
      obtain ⟨y, hy, -, he⟩ := hμ C hC
      simp only [Q, mem_filter, mem_image]
      refine ⟨⟨y, hy, he.symm⟩, fun y' hy' => ?_⟩
      have hC' := (mem_filter.1 hC).1
      exact (mem_filter.1 hC').2 y' hy'.1
    · intro C hC C' hC' he
      obtain ⟨y, hy, hCy, h1⟩ := hμ C hC
      obtain ⟨y', hy', hCy', h2⟩ := hμ C' hC'
      have hyC : y ∈ C.filter (· ∈ bset B₀ Bc) := by
        rw [h1]
        exact mem_filter.2 ⟨hy, ReflTransGen.refl⟩
      rw [he] at hyC
      have hyC' := (mem_filter.1 hyC).1
      rw [hCy', mem_cls] at hyC'
      rw [hCy, hCy', cls_eq hu hyC'.2.2]
    · intro D hD
      simp only [Q, mem_filter, mem_image] at hD
      obtain ⟨⟨y, hy, rfl⟩, hB⟩ := hD
      obtain ⟨hya, hyb⟩ := mem_filter.1 hy
      have hyJ := hbJ y hyb
      have he : (cls A act J y).filter (· ∈ bset B₀ Bc) = clsZ y := by
        ext y'
        simp only [clsZ, Zf, mem_filter, mem_cls]
        constructor
        · rintro ⟨⟨h1, -, h3⟩, h4⟩
          exact ⟨⟨h1, h4⟩, (split_walk_iff h hyb h4 0).1 h3⟩
        · rintro ⟨⟨h1, h4⟩, h3⟩
          exact ⟨⟨h1, hbJ _ h4, (split_walk_iff h hyb h4 0).2 h3⟩, h4⟩
      refine ⟨cls A act J y, ?_, he⟩
      simp only [P2, classes, mem_filter, mem_image, not_forall, not_not]
      refine ⟨⟨⟨y, ⟨hya, hyJ⟩, rfl⟩, fun y' hy' hy'B => ?_⟩, y, self_mem_cls hya hyJ, hyb⟩
      apply hB y' _ hy'B
      rw [← he]
      exact mem_filter.2 ⟨hy', Or.inl hy'B⟩
  have hsplit : classes.card = P1.card + P2.card :=
    (card_filter_add_card_filter_not _).symm
  show classes.card = (∑ s, compsOf A act (Jc s) (Bc s)) + Q.card
  rw [hsplit, hcard1, hcard2]

end Split

end MGraph

end CwApprox

namespace CwApprox

namespace MGraph

variable {Ω ι : Type*}

lemma restrict_congr {A A' : MGraph Ω} {S : Set Ω}
    (h : ∀ u v j, u ∈ S → v ∈ S → (A u v j ↔ A' u v j)) : A.restrict S = A'.restrict S := by
  funext u v j
  apply propext
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h u v j h1 h2).1 h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h u v j h1 h2).2 h3⟩⟩

lemma locArcs_congr {A A' : MGraph Ω} {J B : Set Ω}
    (h : ∀ u v j, u ∈ J → v ∈ J → (u ∈ B ∨ v ∈ B) → (A u v j ↔ A' u v j)) :
    locArcs A J B = locArcs A' J B := by
  funext u v j
  apply propext
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, (h u v j h1 h2 h4).1 h3⟩, h4⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, (h u v j h1 h2 h4).2 h3⟩, h4⟩⟩

lemma compsOf_congr [DecidableEq Ω] {A A' : MGraph Ω} {act act' : Finset Ω} {S S' W : Set Ω}
    (hS : S = S') (hact : ∀ z, z ∈ S → (z ∈ act ↔ z ∈ act'))
    (hA : A.restrict S = A'.restrict S) : compsOf A act S W = compsOf A' act' S' W := by
  subst hS
  classical
  have hf : act.filter (· ∈ S) = act'.filter (· ∈ S) := by
    ext z; simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hact z h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hact z h2).2 h1, h2⟩⟩
  have hc : ∀ z, cls A act S z = cls A' act' S z := by
    intro z
    unfold cls conn
    rw [hf, hA]
  unfold compsOf
  rw [hf]
  congr 2
  exact Finset.image_congr (fun z _ => hc z)

lemma compsOf_empty [DecidableEq Ω] (A : MGraph Ω) (act : Finset Ω) (W : Set Ω) :
    compsOf A act ∅ W = 0 := by
  classical
  unfold compsOf
  simp

end MGraph

end CwApprox
