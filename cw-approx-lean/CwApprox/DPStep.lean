import CwApprox.DPMerge

/-!
# The dynamic programming of Proposition 6.3: one step, the acceptance test, correctness

* `dp_step`: the realizable states at a node `t` are exactly the states `merge t c σs` obtained
  from a local choice `c` at `t` satisfying the local conditions at `t` and realizable states
  `σs` at the two children, such that the combination passes the test `MergeOK` (consistency at
  the edges to the children, no closed walk with exactly one marked arc in the auxiliary graphs).
  At a leaf the states at the children play no role (`step_leaf`).
* `dp_accept`: some realizable state at the root passes the acceptance test (exactly one root,
  and `H` connected) if and only if some choices are good (valid, connected, with exactly one
  root) and leave no closed walk with exactly one marked arc in either comparison graph.
* `dpTab`: the table of the dynamic programming, computed bottom-up along `T` with `Step`;
  `dpTab_eq`: it consists of the realizable states.
* `dp_correct`: together with `search_iff`, the table at the root contains an accepted state if
  and only if `G` has a layout of width at most `b` with `λ_U(X) ≤ p` for all clusters `X` of `T`.
-/

open Finset Relation

namespace CwApprox

namespace MGraph

variable {Ω : Type*} [DecidableEq Ω] {A : MGraph Ω} {act : Finset Ω} {S W : Set Ω}

/-- No component avoids `W` if and only if every vertex is connected to a vertex of `W`. -/
lemma compsOf_zero_iff : compsOf A act S W = 0 ↔
    ∀ z ∈ act, z ∈ S → ∃ y, y ∈ act ∧ y ∈ S ∧ conn A S z y ∧ y ∈ W := by
  classical
  unfold compsOf
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h z hz hzS
    have := h (mem_image_of_mem _ (mem_filter.2 ⟨hz, hzS⟩))
    simp only [not_forall, not_not, exists_prop] at this
    obtain ⟨y, hy, hyW⟩ := this
    obtain ⟨h1, h2, h3⟩ := mem_cls.1 hy
    exact ⟨y, h1, h2, h3, hyW⟩
  · intro h C hC hall
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hC
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨y, h1, h2, h3, h4⟩ := h z hz1 hz2
    exact hall y (mem_cls.2 ⟨h1, h2, h3⟩) h4

/-- One component, avoiding `W`. -/
lemma compsOf_eq_one (hu : Undirected A) {z₀ : Ω} (hz₀ : z₀ ∈ act) (hz₀S : z₀ ∈ S)
    (hconn : ∀ z ∈ act, z ∈ S → conn A S z z₀) (hW : ∀ z ∈ act, z ∈ S → z ∉ W) :
    compsOf A act S W = 1 := by
  classical
  unfold compsOf
  rw [card_eq_one]
  refine ⟨cls A act S z₀, ?_⟩
  ext C
  simp only [mem_filter, mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨z, ⟨hz1, hz2⟩, rfl⟩, -⟩
    exact cls_eq hu (hconn z hz1 hz2)
  · rintro rfl
    refine ⟨⟨z₀, ⟨hz₀, hz₀S⟩, rfl⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2, -⟩ := mem_cls.1 hy
    exact hW y h1 h2

/-- If there is exactly one component and no component meets `W`, all vertices are
connected. -/
lemma compsOf_one_conn (h1 : compsOf A act S W = 1) (hW : ∀ y ∈ act, y ∈ S → y ∉ W) {z z' : Ω}
    (hz : z ∈ act) (hzS : z ∈ S) (hz' : z' ∈ act) (hz'S : z' ∈ S) : conn A S z z' := by
  classical
  unfold compsOf at h1
  obtain ⟨C, hC⟩ := card_eq_one.1 h1
  have key := (eq_singleton_iff_unique_mem.1 hC).2
  have mem : ∀ x ∈ act, x ∈ S → cls A act S x = C := by
    intro x hx hxS
    apply key
    simp only [mem_filter, mem_image]
    refine ⟨⟨x, ⟨hx, hxS⟩, rfl⟩, fun y hy => ?_⟩
    obtain ⟨k1, k2, -⟩ := mem_cls.1 hy
    exact hW y k1 k2
  have : z' ∈ cls A act S z := by
    rw [mem z hz hzS, ← mem z' hz' hz'S]
    exact self_mem_cls hz' hz'S
  exact (mem_cls.1 this).2.2

omit [DecidableEq Ω] in
/-- Walks in a graph all of whose arcs join vertices of `S` stay in `S`. -/
lemma walk_restrict_of {A : MGraph Ω} {S : Set Ω} (hS : ∀ u v j, A u v j → u ∈ S ∧ v ∈ S)
    {x y : Ω × ℕ} (h : walk A x y) : walk (A.restrict S) x y :=
  walk_mono (fun u v j hA => ⟨(hS u v j hA).1, (hS u v j hA).2, hA⟩) h

end MGraph

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

section Aux

omit [Nonempty V] [NeZero b] in
/-- Consistency at an edge depends only on the choices at its two ends. -/
lemma consEdge_congr {χ₁ χ₂ : Config V b} {s : Finset V} {N : Set (Finset V)}
    (hag : AgreeOn HT N χ₁ χ₂) (h1 : s ∈ N) (h2 : IsHier.par HT s ∈ N) :
    χ₁.ConsEdge s ↔ χ₂.ConsEdge s := by
  unfold ConsEdge
  refine forall_congr' fun i => ?_
  have a1 := hag (.lo s i) h1
  have a2 := hag (.up s i) h2
  rw [a1.1, a1.2.1, a2.1, a2.2.1]

omit [Nonempty V] [Fintype V] [DecidableEq V] [NeZero b] in
lemma rtg_of_walk {χ : Config V b} {S : Set (Pos V)} {x y : Pos V × ℕ}
    (h : MGraph.walk ((hG χ).restrict S) x y) :
    ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) x.1 y.1 := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨j, ⟨-, -, -, hA⟩, -, -⟩ := hs
    exact ih.tail hA

omit [Nonempty V] [Fintype V] [DecidableEq V] in
lemma rtg_of_conn {χ : Config V b} {S : Set (Pos V)} {z z' : Pos V}
    (h : MGraph.conn (hG χ) S z z') : ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) z z' :=
  rtg_of_walk h

omit [Nonempty V] [Fintype V] [DecidableEq V] [NeZero b] in
lemma walk_of_rtg {χ : Config V b} {S : Set (Pos V)} (hS : ∀ a c, χ.harc a c → a ∈ S ∧ c ∈ S)
    {z z' : Pos V} (h : ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) z z') :
    MGraph.conn (hG χ) S z z' := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail c d _ hs ih =>
    refine ReflTransGen.tail ih ⟨0, ⟨?_, ?_, rfl, hs⟩, rfl, by norm_num⟩
    · rcases hs with hs | hs
      · exact (hS _ _ hs).1
      · exact (hS _ _ hs).2
    · rcases hs with hs | hs
      · exact (hS _ _ hs).2
      · exact (hS _ _ hs).1

variable (ET : ClassEnc G HT leftT w)

omit [DecidableRel G.Adj] in
/-- The state at `t` only depends on the choices in the subtree of `t`. -/
lemma stateOf_sel {t : Finset V} (ht : t ∈ HT) (χ : Config V b) :
    stateOf HT p ET t (sel HT (subT HT t) fun _ => χ) = stateOf HT p ET t χ := by
  have h1 : ({t} : Set (Finset V)) ⊆ subT HT t := Set.singleton_subset_iff.2 ⟨ht, subset_rfl⟩
  unfold stateOf
  rw [sel_sel h1, sel_sel subset_rfl]

omit [DecidableRel G.Adj] in
lemma stateOf_congr {t : Finset V} (ht : t ∈ HT) {χ χ' : Config V b}
    (h : (sel HT (subT HT t) fun _ => χ) = sel HT (subT HT t) fun _ => χ') :
    stateOf HT p ET t χ = stateOf HT p ET t χ' := by
  rw [← stateOf_sel ET ht χ, ← stateOf_sel ET ht χ', h]

omit [DecidableRel G.Adj] in
lemma glue_eq_of (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) (χ : Config V b) :
    glue HT leftT t (sel HT {t} fun _ => χ) (fun cc => stateOf HT p ET (kid leftT t cc) χ) =
      sel HT (nodeKids leftT t) fun _ => χ := by
  unfold glue
  rw [← sel_pointwise (nodeKids leftT t) χ]
  apply sel_congr_fun
  rintro r (hr | ⟨hc, hr | hr⟩)
  · rw [ite_eq_left hr, hr]
  · have hne : r ≠ t := hr ▸ (kid_spec hT hl ht hc true).2.1.ne
    rw [ite_eq_right hne, ite_eq_left hr, hr]; rfl
  · have hne : r ≠ t := hr ▸ (kid_spec hT hl ht hc false).2.1.ne
    have hne' : r ≠ kid leftT t true := by
      rw [hr]; simp only [kid]; exact hl.left_ne ht hc
    rw [ite_eq_right hne, ite_eq_right hne', hr]; rfl

omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma singleton_subT {r t : Finset V} (hr : r ∈ HT) (hrt : r ⊆ t) :
    ({r} : Set (Finset V)) ⊆ subT HT t :=
  Set.singleton_subset_iff.2 ⟨hr, hrt⟩

omit [Nonempty V] [NeZero b] in
lemma nodeKids_sub_of (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) : nodeKids leftT t ⊆ subT HT t := by
  rintro r (rfl | ⟨hc, rfl | rfl⟩)
  · exact ⟨ht, subset_rfl⟩
  · exact ⟨(kid_spec hT hl ht hc true).1, (kid_spec hT hl ht hc true).2.1.1⟩
  · exact ⟨(kid_spec hT hl ht hc false).1, (kid_spec hT hl ht hc false).2.1.1⟩

omit [Nonempty V] [NeZero b] in
lemma subT_leaf (hT : IsHier univ HT) {t : Finset V} (ht : t ∈ HT) (hc : ¬ 1 < t.card) :
    subT HT t = {t} := by
  ext r
  simp only [subT, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, hrt⟩
    have h1 := hT.card_pos hr
    have h2 := card_le_card hrt
    exact Finset.eq_of_subset_of_card_le hrt (by omega)
  · rintro rfl; exact ⟨ht, subset_rfl⟩

end Aux

section Leaf

variable {t : Finset V} (hc : ¬ 1 < t.card) (c : Config V b) (σs σs' : Bool → St V w b)
include hc

omit [Nonempty V] in
lemma glue_leaf : glue HT leftT t c σs = glue HT leftT t c σs' := by
  unfold glue
  apply sel_congr_fun
  rintro r (hr | ⟨hc', -⟩)
  · rw [ite_eq_left hr, ite_eq_left hr]
  · exact absurd hc' hc

omit [Nonempty V] in
lemma mergeH_leaf : mergeH HT leftT t c σs = mergeH HT leftT t c σs' := by
  unfold mergeH
  rw [glue_leaf hc c σs σs']
  congr 1
  funext cc z z' j
  simp only [hc, false_and]

omit [DecidableRel G.Adj] in
lemma mergeQ_leaf (ET : ClassEnc G HT leftT w) :
    mergeQ HT leftT ET t c σs = mergeQ HT leftT ET t c σs' := by
  funext e
  unfold mergeQ
  rw [glue_leaf hc c σs σs']
  congr 1
  funext cc u v j
  simp only [hc, false_and]

omit [DecidableRel G.Adj] in
/-- At a leaf, the merge does not depend on the states at the (nonexistent) children. -/
lemma merge_leaf (ET : ClassEnc G HT leftT w) :
    merge HT leftT p ET t c σs = merge HT leftT p ET t c σs' := by
  unfold merge mergeZ
  rw [glue_leaf hc c σs σs', mergeH_leaf hc c σs σs', mergeQ_leaf hc c σs σs' ET]
  simp only [ite_eq_right hc]

omit [DecidableRel G.Adj] in
lemma step_leaf (ET : ClassEnc G HT leftT w) (R R' : Bool → Set (St V w b)) :
    Step HT leftT p ET t R = Step HT leftT p ET t R' := by
  ext σ
  simp only [Step, Set.mem_ofPred_eq, hc, false_implies, true_and]

end Leaf

variable (ET : ClassEnc G HT leftT w)

omit [DecidableRel G.Adj] in
/-- Choices satisfying the conditions in the subtree of `t` satisfy them in the subtrees of the
children. -/
lemma subOK_kid {t : Finset V} {χ : Config V b} (h : MergeHyp HT leftT p t χ)
    (hok : SubOK HT p ET t χ) (hc : 1 < t.card) (cc : Bool) :
    SubOK HT p ET (kid leftT t cc) χ := by
  obtain ⟨hkH, hkt, -⟩ := kid_spec h.hT h.hl h.ht hc cc
  have hag : AgreeOn HT (subT HT (kid leftT t cc)) (sel HT (subT HT t) fun _ => χ)
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ) :=
    agree_sel_sel (h.subT_kid_sub hc) subset_rfl
  refine ⟨fun r hr hrk => ?_, fun s hs hsk => ?_, fun e => ?_,
    fun z => sel_cleanAt fun hz => cleanAt_of_sel (hok.clean z) (h.subT_kid_sub hc hz)⟩
  · exact locOK_transfer (sel_sameHost _ _) (sel_sameHost _ _)
      (hag.mono (singleton_subT hr hrk)) (hok.loc r hr (hrk.trans hkt.1))
  · have hsu : s ≠ univ := fun e => hsk.2 (e ▸ subset_univ _)
    exact (consEdge_congr hag ⟨hs, hsk.1⟩
      ⟨(h.hT.par_spec hs hsu).1, par_subset_of_ssubset hkH hsk⟩).1
      (hok.cons s hs (lt_of_lt_of_le hsk hkt.1))
  · rintro ⟨u, hu, hw⟩
    apply hok.good e
    refine ⟨u, ⟨hu.1, hu.2.trans hkt.1⟩, ?_⟩
    rw [← MGraph.restrict_congr (S := Jt HT (carC HT) (kid leftT t cc))
      (A := cmpGraph ET (sel HT (subT HT t) fun _ => χ) e)
      (A' := cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ) e)
      (fun ω ω' j (hω : ω ∈ Jt HT (carC HT) (kid leftT t cc)) _ =>
        h.cmp_kid ET e hc (Or.inl ⟨hω.1, hω.2⟩))] at hw
    exact MGraph.walk_restrict_mono (S := Jt HT (carC HT) (kid leftT t cc))
      (S' := Jt HT (carC HT) t) (fun ω hω => ⟨hω.1, hω.2.trans hkt.1⟩) hw

/-- **The step of the dynamic programming (Claim 6.7).**  The realizable states at `t` are the
merges of a local choice at `t` with realizable states at the children that pass the merge
test. -/
theorem dp_step (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) :
    Real (b := b) HT p ET t = Step HT leftT p ET t (fun cc => Real HT p ET (kid leftT t cc)) := by
  ext σ
  constructor
  · rintro ⟨χ, hok, rfl⟩
    have h : MergeHyp HT leftT p t χ := ⟨hT, hl, ht, hok.loc, hok.cons⟩
    have hkids : ∀ e, ∀ cc, 1 < t.card → ¬ ∃ u ∈ Jt HT (carC HT) (kid leftT t cc), MGraph.walk
        (MGraph.restrict (cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ) e)
          (Jt HT (carC HT) (kid leftT t cc))) (u, 0) (u, 1) :=
      fun e cc hc => (subOK_kid ET h hok hc cc).good e
    refine ⟨sel HT {t} fun _ => χ, fun cc => stateOf HT p ET (kid leftT t cc) χ,
      (sel_sel subset_rfl _).symm,
      fun z => sel_cleanAt fun hz => cleanAt_of_sel (hok.clean z) (singleton_subT ht subset_rfl hz),
      ?_, fun hc cc => ⟨χ, subOK_kid ET h hok hc cc, rfl⟩,
      ⟨fun hc cc => ?_, fun e hb => hok.good e ((h.bad_iff ET e (hkids e)).2 hb)⟩,
      h.merge_eq ET⟩
    · exact locOK_transfer (sel_sameHost _ _) (sel_sameHost _ _)
        (agree_sel_sel (singleton_subT ht subset_rfl) subset_rfl)
        (hok.loc t ht subset_rfl)
    · obtain ⟨hkH, hkt, hka⟩ := kid_spec hT hl ht hc cc
      rw [h.glue_eq ET]
      have hkN : kid leftT t cc ∈ nodeKids leftT t := Or.inr ⟨hc, by cases cc <;> simp⟩
      have hpN : IsHier.par HT (kid leftT t cc) ∈ nodeKids leftT t := by
        rw [hka.2.2]; exact Or.inl rfl
      exact (consEdge_congr (agree_sel_sel h.nodeKids_sub subset_rfl) hkN hpN).1
        (hok.cons _ hkH hkt)
  · rintro ⟨c, σs, hcc, hcl, hloc, hR, hok, rfl⟩
    by_cases hc : 1 < t.card
    · -- an inner node: glue realizations at the children and the local choice at `t`
      have hR' : ∀ cc, ∃ χ', SubOK HT p ET (kid leftT t cc) χ' ∧
          σs cc = stateOf HT p ET (kid leftT t cc) χ' := fun cc => hR hc cc
      choose χs hχs using hR'
      have hspec := fun cc => kid_spec hT hl ht hc cc
      have hdisj : Disjoint (kid leftT t true) (kid leftT t false) :=
        kid_disj hl ht hc (show true ≠ false from Bool.noConfusion)
      obtain ⟨f, hf⟩ : ∃ f : Finset V → Config V b, f = fun r =>
          if r ⊆ kid leftT t true then χs true else if r ⊆ kid leftT t false then χs false
          else c := ⟨_, rfl⟩
      obtain ⟨χ, hχ⟩ : ∃ χ : Config V b, χ = sel HT (subT HT t) f := ⟨_, rfl⟩
      have hF1 : ∀ cc, ∀ r ∈ subT HT (kid leftT t cc), f r = χs cc := by
        intro cc r hr
        cases cc
        · have hn : ¬ r ⊆ kid leftT t true := by
            intro hsub
            obtain ⟨x, hx⟩ := hT.nonempty _ hr.1
            exact disjoint_left.1 hdisj (hsub hx) (hr.2 hx)
          simp only [hf, ite_eq_right hn, ite_eq_left hr.2]
        · simp only [hf, ite_eq_left hr.2]
      have hF2 : f t = c := by
        have h1 : ¬ t ⊆ kid leftT t true := fun h' => (hspec true).2.1.2 h'
        have h2 : ¬ t ⊆ kid leftT t false := fun h' => (hspec false).2.1.2 h'
        simp only [hf, ite_eq_right h1, ite_eq_right h2]
      have hsubK : ∀ cc, subT HT (kid leftT t cc) ⊆ subT HT t := fun cc r hr =>
        ⟨hr.1, hr.2.trans (hspec cc).2.1.1⟩
      have hF3 : ∀ cc, (sel HT (subT HT (kid leftT t cc)) fun _ => χ) =
          sel HT (subT HT (kid leftT t cc)) fun _ => χs cc := by
        intro cc
        rw [hχ, sel_sel (hsubK cc)]
        exact sel_congr_fun (hF1 cc)
      have hF4 : ∀ cc, stateOf HT p ET (kid leftT t cc) χ = σs cc := by
        intro cc
        rw [(hχs cc).2]
        exact stateOf_congr ET (hspec cc).1 (hF3 cc)
      have hF5 : (sel HT {t} fun _ => χ) = c := by
        rw [hχ, sel_sel (singleton_subT ht subset_rfl), hcc]
        exact sel_congr_fun fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hF2
      have hσs : (fun cc => stateOf HT p ET (kid leftT t cc) χ) = σs := funext hF4
      have hloc' : ∀ r ∈ HT, r ⊆ t → (sel HT (subT HT t) fun _ => χ).LocOK HT p r := by
        intro r hr hrt
        by_cases hre : r = t
        · rw [hre]
          refine locOK_transfer (by rw [hcc]; exact sel_sameHost _ _) (sel_sameHost _ _) ?_ hloc
          rw [← hF5]
          exact agree_sel_sel subset_rfl (singleton_subT ht subset_rfl)
        · obtain ⟨cc, hcc'⟩ := kid_cover hT hl ht hc hr
            (Finset.ssubset_iff_subset_ne.2 ⟨hrt, hre⟩)
          have := (hχs cc).1.loc r hr hcc'
          rw [← hF3 cc] at this
          exact locOK_transfer (sel_sameHost _ _) (sel_sameHost _ _)
            (agree_sel_sel (singleton_subT hr hcc') (singleton_subT hr hrt)) this
      have hcons' : ∀ s ∈ HT, s ⊂ t → (sel HT (subT HT t) fun _ => χ).ConsEdge s := by
        intro s hs hst
        obtain ⟨cc, hsk⟩ := kid_cover hT hl ht hc hs hst
        by_cases hse : s = kid leftT t cc
        · rw [hse]
          have h1 := hok.1 hc cc
          rw [← hF5, ← hσs, glue_eq_of ET hT hl ht χ] at h1
          have hkN : kid leftT t cc ∈ nodeKids leftT t := Or.inr ⟨hc, by cases cc <;> simp⟩
          have hpN : IsHier.par HT (kid leftT t cc) ∈ nodeKids leftT t := by
            rw [(hspec cc).2.2.2.2]; exact Or.inl rfl
          exact (consEdge_congr (agree_sel_sel (nodeKids_sub_of hT hl ht) subset_rfl)
            hkN hpN).2 h1
        · have hss : s ⊂ kid leftT t cc := Finset.ssubset_iff_subset_ne.2 ⟨hsk, hse⟩
          have hsu : s ≠ univ := fun e => hss.2 (e ▸ subset_univ _)
          have := (hχs cc).1.cons s hs hss
          rw [← hF3 cc] at this
          exact (consEdge_congr (agree_sel_sel (hsubK cc) subset_rfl) ⟨hs, hsk⟩
            ⟨(hT.par_spec hs hsu).1, par_subset_of_ssubset (hspec cc).1 hss⟩).2 this
      have h : MergeHyp HT leftT p t χ := ⟨hT, hl, ht, hloc', hcons'⟩
      have hgood : ∀ e, ¬ ∃ u ∈ Jt HT (carC HT) t, MGraph.walk (MGraph.restrict
          (cmpGraph ET (sel HT (subT HT t) fun _ => χ) e) (Jt HT (carC HT) t)) (u, 0) (u, 1) := by
        intro e hb
        have hkids : ∀ cc, 1 < t.card → ¬ ∃ u ∈ Jt HT (carC HT) (kid leftT t cc), MGraph.walk
            (MGraph.restrict (cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ) e)
              (Jt HT (carC HT) (kid leftT t cc))) (u, 0) (u, 1) := by
          intro cc _
          rw [hF3 cc]
          exact (hχs cc).1.good e
        have := (h.bad_iff ET e hkids).1 hb
        rw [hF5, hσs] at this
        exact hok.2 e this
      have hclean : (sel HT (subT HT t) fun _ => χ).Clean HT p := by
        intro z
        refine sel_cleanAt fun hz => ?_
        rw [hχ]
        refine sel_cleanAt fun hz' => ?_
        by_cases hzt : z.host HT = t
        · rw [hzt, hF2]
          exact hcl z
        · obtain ⟨cc, hcc'⟩ := kid_cover hT hl ht hc hz'.1
            (Finset.ssubset_iff_subset_ne.2 ⟨hz'.2, hzt⟩)
          rw [hF1 cc _ ⟨hz'.1, hcc'⟩]
          exact cleanAt_of_sel ((hχs cc).1.clean z) ⟨hz'.1, hcc'⟩
      refine ⟨χ, ⟨hloc', hcons', hgood, hclean⟩, ?_⟩
      rw [h.merge_eq ET, hF5, hσs]
    · -- a leaf: the local choice alone
      have hsub := subT_leaf hT ht hc
      have hcT : (sel HT (subT HT t) fun _ => c) = c := by rw [hsub, ← hcc]
      have hloc' : ∀ r ∈ HT, r ⊆ t → (sel HT (subT HT t) fun _ => c).LocOK HT p r := by
        intro r hr hrt
        have hrt' : r ∈ subT HT t := ⟨hr, hrt⟩
        rw [hsub] at hrt'
        rw [hcT, Set.mem_singleton_iff.1 hrt']
        exact hloc
      have hcons' : ∀ s ∈ HT, s ⊂ t → (sel HT (subT HT t) fun _ => c).ConsEdge s := by
        intro s hs hst
        have hst' : s ∈ subT HT t := ⟨hs, hst.1⟩
        rw [hsub] at hst'
        rw [Set.mem_singleton_iff.1 hst'] at hst
        exact absurd hst (lt_irrefl t)
      have h : MergeHyp HT leftT p t c := ⟨hT, hl, ht, hloc', hcons'⟩
      have hgood : ∀ e, ¬ ∃ u ∈ Jt HT (carC HT) t, MGraph.walk (MGraph.restrict
          (cmpGraph ET (sel HT (subT HT t) fun _ => c) e) (Jt HT (carC HT) t)) (u, 0) (u, 1) := by
        intro e hb
        have := (h.bad_iff ET e (fun cc hc' => absurd hc' hc)).1 hb
        rw [← hcc, mergeQ_leaf hc c _ σs ET] at this
        exact hok.2 e this
      refine ⟨c, ⟨hloc', hcons', hgood, by rw [hcT]; exact hcl⟩, ?_⟩
      rw [h.merge_eq ET, ← hcc]
      exact merge_leaf hc c σs _ ET

omit [DecidableRel G.Adj] in
/-- **The acceptance test (Proposition 6.3).**  Some realizable state at the root passes the
acceptance test if and only if some choices are good and leave no closed walk with exactly one
marked arc in either comparison graph. -/
theorem dp_accept (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) :
    (∃ σ ∈ Real (b := b) HT p ET (univ : Finset V), Accept σ) ↔
      ∃ χ : Config V b, ∃ ρ, χ.Good HT p ρ ∧ NoBadWalk ET χ := by
  classical
  have hU : (univ : Finset V) ∈ HT := hT.top_mem
  constructor
  · rintro ⟨σ, ⟨χ, hok, rfl⟩, hacc⟩
    set χU := sel HT (subT HT univ) fun _ => χ with hχU
    have h : MergeHyp HT leftT p univ χ := ⟨hT, hl, hU, hok.loc, hok.cons⟩
    have tid : χU.Tidy HT p := h.tidy
    -- validity
    have hvalid : χU.Valid HT p := by
      refine ⟨fun r hr => hok.loc r hr (subset_univ r), fun z hz => hz.1.1,
        fun z z' hz => hz.1.1, fun s i => ?_⟩
      by_cases hs : s ∈ HT ∧ s ≠ univ
      · exact hok.cons s hs.1 (ssubset_univ_iff.2 hs.2) i
      · have h1 : ¬ χU.act (.lo s i) := fun ha => hs ⟨(tid.1 _ ha).1, (tid.1 _ ha).2.1⟩
        have h2 : ¬ χU.act (.up s i) := fun ha => hs ⟨(tid.1 _ ha).1, (tid.1 _ ha).2.1⟩
        exact ⟨iff_of_false h1 h2, fun ha => absurd ha h1⟩
    -- the root
    have hr1 : (rootsF HT p χU).card = 1 := by
      have := hacc.1
      change min 2 (rootsF HT p χU).card = 1 at this
      omega
    obtain ⟨ρ, hρ⟩ := card_eq_one.1 hr1
    have hρr : χU.IsRoot ρ := by
      have : ρ ∈ rootsF HT p χU := by rw [hρ]; exact mem_singleton_self ρ
      exact (mem_filter.1 this).2
    have huniq : ∀ z, χU.IsRoot z → z = ρ := by
      intro z hz
      have : z ∈ rootsF HT p χU := mem_filter.2 ⟨(Pos.mem_all HT).2 (tid.1 z hz.1), hz⟩
      rw [hρ] at this
      exact mem_singleton.1 this
    -- connectivity
    have hJ : ∀ y, χU.act y → y ∈ actF HT p χU ∧ y ∈ Jt HT (Pos.host HT) univ := fun y hy =>
      ⟨h.mem_actF.2 hy, hy.1.1, subset_univ _⟩
    have hsym : ∀ a c, (χU.harc a c ∨ χU.harc c a) → (χU.harc c a ∨ χU.harc a c) :=
      fun a c h' => h'.symm
    have hconn : χU.Connected := by
      intro z z' hz hz'
      rcases hacc.2 with ⟨hc0, z₀, hz₀, hpart⟩ | ⟨hc1, hnone⟩
      · have h0 : MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ) = 0 := by
          change min 2 (MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ)) = 0 at hc0
          omega
        have hz0 := MGraph.compsOf_zero_iff.1 h0
        obtain ⟨y, hy1, -, hy3, hy4⟩ := hz0 z (hJ z hz).1 (hJ z hz).2
        obtain ⟨y', hy1', -, hy3', hy4'⟩ := hz0 z' (hJ z' hz').1 (hJ z' hz').2
        have r2 := rtg_of_walk (hpart y ⟨hy4, (h.mem_actF.1 hy1).2⟩).2.2
        have r3 := rtg_of_walk (hpart y' ⟨hy4', (h.mem_actF.1 hy1').2⟩).2.2
        exact ((rtg_of_conn hy3).trans (rtg_symm hsym r2)).trans
          (r3.trans (rtg_symm hsym (rtg_of_conn hy3')))
      · have h1 : MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ) = 1 := by
          change min 2 (MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ)) = 1 at hc1
          omega
        exact rtg_of_conn (MGraph.compsOf_one_conn h1
          (fun y hy _ hyB => hnone y ⟨hyB, (h.mem_actF.1 hy).2⟩)
          (hJ z hz).1 (hJ z hz).2 (hJ z' hz').1 (hJ z' hz').2)
    -- no bad walk
    have hnb : NoBadWalk ET χU := by
      rintro e ⟨ω, hw⟩
      have hloc := cmp_local ET hT tid e
      have hω : ω ∈ Jt HT (carC HT) univ := by
        rcases ReflTransGen.cases_tail hw with he | ⟨x, -, j, hA, -, -⟩
        · exact absurd he (by simp)
        · exact ⟨(hloc _ _ _ hA).2.1, subset_univ _⟩
      exact hok.good e ⟨ω, hω, MGraph.walk_restrict_of (S := Jt HT (carC HT) univ) (fun u v j hA =>
        ⟨⟨(hloc _ _ _ hA).1, subset_univ _⟩, ⟨(hloc _ _ _ hA).2.1, subset_univ _⟩⟩) hw⟩
    exact ⟨χU, ρ, ⟨hvalid, hconn, hρr, huniq⟩, hnb⟩
  · rintro ⟨χ₀, ρ, hg₀, hnb₀⟩
    have hg := cleanCfg_good hg₀
    have hnb := (cleanCfg_noBadWalk hT hg₀ ET).2 hnb₀
    have hcl : (cleanCfg HT p χ₀).Clean HT p := cleanCfg_clean χ₀
    generalize cleanCfg HT p χ₀ = χ at hg hnb hcl
    have hv := hg.valid
    have sh : SameHost HT χ := fun z z' hl =>
      ((hv.loc_ok _ (hv.loc_host z z' hl)).loc z z' rfl hl).2.2.1
    have tidχ : χ.Tidy HT p := by
      refine ⟨fun z hz => (hv.loc_ok _ (hv.act_host z hz)).valid z rfl hz, fun z z' hl => ?_⟩
      obtain ⟨k1, k2, k3, -⟩ := (hv.loc_ok _ (hv.loc_host z z' hl)).loc z z' rfl hl
      exact ⟨k1, k2, k3⟩
    set χU := sel HT (subT HT univ) fun _ => χ with hχU
    have hmemU : ∀ r, r ∈ HT → r ∈ subT HT univ := fun r hr => ⟨hr, subset_univ r⟩
    have hag : AgreeOn HT (subT HT univ) χU χ := sel_agree_self χ sh
    have hact : ∀ z, χU.act z ↔ χ.act z := fun z =>
      ⟨fun h' => h'.2, fun h' => ⟨hmemU _ (hv.act_host z h'), h'⟩⟩
    have hlocE : ∀ a z, χU.loc a z ↔ χ.loc a z := fun a z =>
      ⟨fun h' => h'.2.2, fun h' => ⟨hmemU _ (hv.loc_host a z h'), sh a z h', h'⟩⟩
    have tidU : χU.Tidy HT p := by
      refine ⟨fun z hz => tidχ.1 z ((hact z).1 hz), fun z z' hl => ?_⟩
      obtain ⟨k1, k2, k3⟩ := tidχ.2 z z' ((hlocE z z').1 hl)
      exact ⟨(hact z).2 k1, (hact z').2 k2, k3⟩
    have hharc : ∀ u v, χU.harc u v ↔ χ.harc u v := by
      intro u v
      by_cases hu : u.host HT ∈ HT
      · by_cases hvv : v.host HT ∈ HT
        · exact harc_congr hag (hmemU _ hu) (hmemU _ hvv)
        · exact iff_of_false (fun h' => hvv (harc_local hT tidU h').2.1)
            (fun h' => hvv (harc_local hT tidχ h').2.1)
      · exact iff_of_false (fun h' => hu (harc_local hT tidU h').1)
          (fun h' => hu (harc_local hT tidχ h').1)
    have hd : ∀ z, z.host HT ∈ subT HT univ → χU.φ z = χ.φ z ∧ χU.M z = χ.M z ∧
        (∀ z', χU.isLeft z z' ↔ χ.isLeft z z') ∧ χU.lab z = χ.lab z := fun z hz =>
      ⟨(hag z hz).2.2.2.2.1, (hag z hz).2.2.2.2.2.1, (hag z hz).2.2.2.1, (hag z hz).2.2.2.2.2.2⟩
    have hhat : ∀ x, ({x} : Finset V) ∈ subT HT univ → χU.hat HT x = χ.hat HT x :=
      fun x hx => hat_congr (hag.mono (by rintro r rfl; exact hx))
    have hok : SubOK HT p ET univ χ := by
      refine ⟨fun r hr _ => ?_, fun s hs hsu => ?_, fun e ⟨u, _, hw⟩ => ?_, sel_clean hcl⟩
      · exact locOK_transfer sh (sel_sameHost _ _)
          (hag.symm.mono (singleton_subT hr (subset_univ r))) (hv.loc_ok r hr)
      · exact (consEdge_congr hag (hmemU s hs) (hmemU _ (hT.par_spec hs hsu.ne).1)).2 (hv.cons s)
      · refine hnb e ⟨u, MGraph.walk_mono (fun ω ω' j hA => ?_) hw⟩
        obtain ⟨h1, -, h3⟩ := hA
        exact cmp_congr ET e (fun a c _ => hharc a c) hd hhat (Or.inl ⟨h1.1, h1.2⟩) h3
    refine ⟨stateOf HT p ET univ χ, ⟨χ, hok, rfl⟩, ?_, ?_⟩
    · -- exactly one root
      have hR : rootsF HT p χU = {ρ} := by
        ext z
        simp only [rootsF, mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, hz1, hz2, hz3⟩
          exact hg.uniq z ⟨(hact z).1 hz1, hz2, fun a ha => hz3 a ((hlocE a z).2 ha)⟩
        · rintro rfl
          exact ⟨(Pos.mem_all HT).2 (tidχ.1 _ hg.root.1), (hact _).2 hg.root.1, hg.root.2.1,
            fun a ha => hg.root.2.2 a ((hlocE a _).1 ha)⟩
      have : (rootsF HT p χU).card = 1 := by rw [hR, card_singleton]
      change min 2 (rootsF HT p χU).card = 1
      omega
    · -- connectivity
      have hJ : ∀ z, χ.act z → z ∈ actF HT p χU ∧ z ∈ Jt HT (Pos.host HT) univ := fun z hz =>
        ⟨mem_filter.2 ⟨(Pos.mem_all HT).2 (tidχ.1 z hz), (hact z).2 hz⟩, hv.act_host z hz,
          subset_univ _⟩
      have hactF : ∀ z, z ∈ actF HT p χU → χ.act z := fun z hz => (hact z).1 (mem_filter.1 hz).2
      have hconnU : ∀ z z', χ.act z → χ.act z' →
          MGraph.conn (hG χU) (Jt HT (Pos.host HT) univ) z z' := by
        intro z z' hz hz'
        have h' : ReflTransGen (fun a c => χU.harc a c ∨ χU.harc c a) z z' :=
          ReflTransGen.mono (fun a c hac => by rwa [hharc a c, hharc c a]) _ _
            (hg.conn z z' hz hz')
        exact walk_of_rtg (S := Jt HT (Pos.host HT) univ) (fun a c hac => ⟨⟨(harc_local hT tidU hac).1, subset_univ _⟩,
          ⟨(harc_local hT tidU hac).2.1, subset_univ _⟩⟩) h'
      by_cases h0 : ∃ z₀, χ.act z₀ ∧ z₀.host HT = univ
      · obtain ⟨z₀, hz₀, hz₀u⟩ := h0
        have hc0 : MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ) = 0 :=
          MGraph.compsOf_zero_iff.2 fun z hz _ =>
            ⟨z₀, (hJ z₀ hz₀).1, (hJ z₀ hz₀).2, hconnU z z₀ (hactF z hz) hz₀, hz₀u⟩
        left
        refine ⟨?_, z₀, ⟨hz₀u, hz₀⟩, fun z' hz' => ⟨hz₀u, hz'.1, hconnU z₀ z' hz₀ hz'.2⟩⟩
        change min 2 (MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
          (Bt (Pos.host HT) univ)) = 0
        omega
      · push Not at h0
        have hc1 : MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
            (Bt (Pos.host HT) univ) = 1 :=
          MGraph.compsOf_eq_one (hG_undirected _) (hJ ρ hg.root.1).1 (hJ ρ hg.root.1).2
            (fun z hz _ => hconnU z ρ (hactF z hz) hg.root.1)
            (fun z hz _ hzB => h0 z (hactF z hz) hzB)
        right
        refine ⟨?_, fun z hz => h0 z hz.2 hz.1⟩
        change min 2 (MGraph.compsOf (hG χU) (actF HT p χU) (Jt HT (Pos.host HT) univ)
          (Bt (Pos.host HT) univ)) = 1
        omega

/-- **The table of the dynamic programming**, computed bottom-up along `T`: the states at `t`
are obtained by `Step` from the tables at the children. -/
noncomputable def dpTab (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (ET : ClassEnc G HT leftT w) (t : Finset V) : Set (St V w b) :=
  Step HT leftT p ET t fun cc =>
    if _h : (kid leftT t cc).card < t.card then dpTab HT leftT p ET (kid leftT t cc) else ∅
termination_by t.card

/-- The table consists of the realizable states. -/
theorem dpTab_eq (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) :
    ∀ t ∈ HT, dpTab (b := b) HT leftT p ET t = Real HT p ET t := by
  suffices H : ∀ n, ∀ t ∈ HT, t.card = n → dpTab (b := b) HT leftT p ET t = Real HT p ET t from
    fun t ht => H _ t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    rw [dpTab, dp_step ET hT hl ht]
    by_cases hc : 1 < t.card
    · congr 1
      funext cc
      obtain ⟨hkH, hkt, -⟩ := kid_spec hT hl ht hc cc
      have hlt : (kid leftT t cc).card < t.card := card_lt_card hkt
      rw [dite_eq_left hlt]
      exact ih _ (hn ▸ hlt) _ hkH rfl
    · exact step_leaf hc ET _ _

end Config

/-- **Proposition 6.3 (correctness of the search).**  For `n ≥ 2`, `G` has a layout of width at
most `b` with `λ_U(X) ≤ p` for every cluster `X` of `T` if and only if the table of the dynamic
programming at the root of `T` contains a state passing the acceptance test. -/
theorem dp_correct {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
    {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {w p : ℕ} (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) (hn : 1 < Fintype.card V) :
    (∃ U : Layout V, U.width G ≤ b ∧ ∀ X ∈ HT, sepCost U X ≤ p) ↔
      ∃ σ ∈ Config.dpTab (b := b) HT leftT p ET univ, Config.Accept σ := by
  rw [Config.dpTab_eq ET hT hl univ hT.top_mem, Config.dp_accept ET hT hl]
  exact search_iff hT hl ET hn (Nat.pos_of_ne_zero (NeZero.ne b))

end CwApprox
