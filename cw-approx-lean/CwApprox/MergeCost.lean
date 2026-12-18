import CwApprox.Work

/-!
# The cost of one merge (Claim 6.7)

Claim 6.7 processes a combination (a local choice `c` at `t` and one realizable state at each
child) by building the auxiliary graphs `L` on `B × {0, 1}` and computing transitive closures;
since `|B| = O(ξ)`, this takes `O(ξ³)` time.  Here we prove the size part: for every combination
enumerated by the dynamic programming that passes the consistency test at the edges below `t`
(the first part of `MergeOK`), every arc of the auxiliary graphs `mergeH`, `mergeQ` is a loop
without marks or joins two vertices of an explicit finite set:

* `vertsH`: the valid positions at `t` and at its children, at most `18p + 3`
  (`card_vertsH_le`);
* `vertsQ`: the incidences decoded from the local choices at `t` and at its children (`dec`), at
  most `3(6w + (6p + 1)8b) ≤ 144ξ` (`card_vertsQ_le`, `card_vertsQ_le_xi`);

(`mergeH_arc`, `mergeQ_arc`, summarized in `merge_small`).  By `MGraph.walk_iff_restrict` and
`MGraph.walk_stay`, all walks used by `merge` and `MergeOK` (the partition `𝒫_t`, the relations
`Reach_{t, j}`, the closed walks with one marked arc, the merged parts of `Z`) are walks in `L`
restricted to these sets.  The `O(ξ³)` time of a transitive closure on `O(ξ)` vertices is not
formalized.
-/

open Finset Relation

set_option synthInstance.maxSize 4096

namespace CwApprox

namespace MGraph

variable {Ω ι : Type*}

/-- In the auxiliary graph of a splitting, every arc is a loop without marks (a trivial walk in a
child) or joins two vertices of `B` lying in `P`, when the arcs of `A` inside `J` join vertices
of `P`. -/
lemma auxL_arc {A : MGraph Ω} {J B₀ : Set Ω} {Jc Bc : ι → Set Ω} (h : SplitHyp A J B₀ Jc Bc)
    {P : Set Ω} (hP : ∀ u v j, A u v j → u ∈ J → v ∈ J → u ∈ P ∧ v ∈ P) {u v : Ω} {j : ℕ}
    (huv : auxL (childReach A Jc Bc) (locArcs A J B₀) u v j) :
    (u = v ∧ j = 0) ∨ (u ∈ bset B₀ Bc ∧ u ∈ P ∧ v ∈ bset B₀ Bc ∧ v ∈ P) := by
  rcases huv with ⟨s, hu, hv, hw⟩ | ⟨⟨hu, hv, ha⟩, hb⟩
  · rcases ReflTransGen.cases_head hw with he | ⟨x, ⟨j₁, ⟨hu', hx', ha₁⟩, -, -⟩, -⟩
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨he.1, he.2.symm⟩
    · have huP : u ∈ P := (hP _ _ _ ha₁ (h.Jc_sub s hu') (h.Jc_sub s hx')).1
      refine Or.inr ⟨Or.inr ⟨s, hu⟩, huP, Or.inr ⟨s, hv⟩, ?_⟩
      rcases ReflTransGen.cases_tail hw with he | ⟨y, -, ⟨j₂, ⟨hy', hv', ha₂⟩, -, -⟩⟩
      · simp only [Prod.mk.injEq] at he
        rw [he.1]
        exact huP
      · exact (hP _ _ _ ha₂ (h.Jc_sub s hy') (h.Jc_sub s hv')).2
  · have hPuv := hP u v j ha hu hv
    rcases h.arc u v j ha hu hv with ⟨s, hus, hvs⟩ | ⟨-, hub, hvb⟩
    · exfalso
      rcases hb with hb | hb
      · exact h.disj₀ s u hus hb
      · exact h.disj₀ s v hvs hb
    · exact Or.inr ⟨hub, hPuv.1, hvb, hPuv.2⟩

/-- If every arc is a loop without marks or joins two vertices of `B`, walks from `B` stay in
`B` and use only arcs inside `B`. -/
lemma walk_restrict_loop {A : MGraph Ω} {B : Set Ω}
    (hA : ∀ u v j, A u v j → (u = v ∧ j = 0) ∨ (u ∈ B ∧ v ∈ B)) {x y : Ω × ℕ} (hx : x.1 ∈ B)
    (hw : walk A x y) : walk (A.restrict B) x y ∧ y.1 ∈ B := by
  induction hw with
  | refl => exact ⟨ReflTransGen.refl, hx⟩
  | tail _ hs ih =>
    obtain ⟨hw', hz⟩ := ih
    obtain ⟨j, ha, h1, h2⟩ := hs
    rcases hA _ _ _ ha with ⟨he, rfl⟩ | ⟨-, hb⟩
    · have hy : _ ∈ B := he ▸ hz
      exact ⟨hw'.tail ⟨0, ⟨hz, hy, ha⟩, h1, h2⟩, hy⟩
    · exact ⟨hw'.tail ⟨j, ⟨hz, hb, ha⟩, h1, h2⟩, hb⟩

/-- Walks from a vertex of `B` are the walks inside `B`. -/
lemma walk_iff_restrict {A : MGraph Ω} {B : Set Ω}
    (hA : ∀ u v j, A u v j → (u = v ∧ j = 0) ∨ (u ∈ B ∧ v ∈ B)) {x y : Ω × ℕ} (hx : x.1 ∈ B) :
    walk A x y ↔ walk (A.restrict B) x y :=
  ⟨fun hw => (walk_restrict_loop hA hx hw).1, walk_mono fun _ _ _ h => h.2.2⟩

/-- Walks from a vertex outside `B` are trivial. -/
lemma walk_stay {A : MGraph Ω} {B : Set Ω}
    (hA : ∀ u v j, A u v j → (u = v ∧ j = 0) ∨ (u ∈ B ∧ v ∈ B)) {x y : Ω × ℕ} (hx : x.1 ∉ B)
    (hw : walk A x y) : y = x := by
  induction hw with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    obtain ⟨j, ha, h1, -⟩ := hs
    rcases hA _ _ _ ha with ⟨he, rfl⟩ | ⟨hb, -⟩
    · exact Prod.ext he.symm (by omega)
    · exact absurd hb hx

end MGraph

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

/-! ### The vertex sets -/

/-- The vertex set of the auxiliary graph `L` for `𝒫_t`: the valid positions at `t` and at its
children. -/
def vertsH (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ) (t : Finset V) :
    Finset (Pos V) :=
  posAt HT p t ∪
    if 1 < t.card then posAt HT p (kid leftT t true) ∪ posAt HT p (kid leftT t false) else ∅

omit [Nonempty V] in
lemma card_vertsH_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V) :
    (vertsH HT leftT p t).card ≤ 18 * p + 3 := by
  unfold vertsH
  have h0 := card_posAt (p := p) hT hl t
  have h1 := card_posAt (p := p) hT hl (kid leftT t true)
  have h2 := card_posAt (p := p) hT hl (kid leftT t false)
  refine (card_union_le _ _).trans ?_
  split_ifs
  · have := card_union_le (posAt HT p (kid leftT t true)) (posAt HT p (kid leftT t false))
    omega
  · rw [card_empty]
    omega

omit [Nonempty V] in
lemma mem_vertsH {t : Finset V} {z : Pos V}
    (hb : z ∈ MGraph.bset (Bt (Pos.host HT) t) (Bk leftT (Pos.host HT) t)) (hz : z.Valid HT p) :
    z ∈ vertsH HT leftT p t := by
  unfold vertsH
  rcases hb with hb | ⟨cc, hc, hb⟩
  · exact mem_union_left _ (mem_posAt.2 ⟨hz, hb⟩)
  · rw [ite_eq_left hc]
    cases cc
    · exact mem_union_right _ (mem_union_right _ (mem_posAt.2 ⟨hz, hb⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_posAt.2 ⟨hz, hb⟩))

/-- The vertex set of the auxiliary graphs `L` for the comparison graphs: the incidences decoded
from the local choices at `t` and at its children. -/
noncomputable def vertsQ (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (t : Finset V) (c : Config V b) (σs : Bool → St V w b) : Finset (CV V w b) :=
  univ.image (dec HT leftT p t c) ∪
    if 1 < t.card then univ.image (dec HT leftT p (kid leftT t true) (σs true).loc) ∪
      univ.image (dec HT leftT p (kid leftT t false) (σs false).loc) else ∅

omit [Nonempty V] [NeZero b] in
lemma card_idx (t : Finset V) :
    Fintype.card (Idx HT p t w b) = 6 * w + (posAt HT p t).card * (8 * b) := by
  simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe]
  ring

omit [Nonempty V] [NeZero b] in
lemma card_vertsQ_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V)
    (c : Config V b) (σs : Bool → St V w b) :
    (vertsQ HT leftT p t c σs).card ≤ 3 * (6 * w + (6 * p + 1) * (8 * b)) := by
  have hI : ∀ (s : Finset V) (c' : Config V b),
      (univ.image (dec (w := w) HT leftT p s c')).card ≤ 6 * w + (6 * p + 1) * (8 * b) := by
    intro s c'
    refine card_image_le.trans ?_
    rw [card_univ, card_idx]
    have := card_posAt (p := p) hT hl s
    gcongr
  unfold vertsQ
  refine (card_union_le _ _).trans ?_
  have h0 := hI t c
  split_ifs
  · have := card_union_le (univ.image (dec (w := w) HT leftT p (kid leftT t true) (σs true).loc))
      (univ.image (dec (w := w) HT leftT p (kid leftT t false) (σs false).loc))
    have h1 := hI (kid leftT t true) (σs true).loc
    have h2 := hI (kid leftT t false) (σs false).loc
    omega
  · rw [card_empty]
    omega

omit [Nonempty V] [NeZero b] in
lemma card_vertsQ_le_xi (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V)
    (c : Config V b) (σs : Bool → St V w b) :
    (vertsQ HT leftT p t c σs).card ≤ 144 * ((p + 1) * (w + b + 1)) := by
  refine (card_vertsQ_le hT hl t c σs).trans ?_
  nlinarith [Nat.zero_le (p * w), Nat.zero_le (p * b), Nat.zero_le p, Nat.zero_le w,
    Nat.zero_le b]

/-! ### Gluing a combination -/

omit [Nonempty V] in
lemma MergeHyp.toKid {t : Finset V} {χ : Config V b} (h : MergeHyp HT leftT p t χ)
    (hc : 1 < t.card) (cc : Bool) : MergeHyp HT leftT p (kid leftT t cc) χ := by
  obtain ⟨hkH, hkt, -⟩ := kid_spec h.hT h.hl h.ht hc cc
  have hag : AgreeOn HT (subT HT (kid leftT t cc)) (sel HT (subT HT t) fun _ => χ)
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ) :=
    agree_sel_sel (h.subT_kid_sub hc) subset_rfl
  refine ⟨h.hT, h.hl, hkH, fun r hr hrk => ?_, fun s hs hsk => ?_⟩
  · exact locOK_transfer (sel_sameHost _ _) (sel_sameHost _ _)
      (hag.mono (singleton_subT hr hrk)) (h.loc r hr (hrk.trans hkt.1))
  · have hsu : s ≠ univ := fun e => hsk.2 (e ▸ subset_univ _)
    exact (consEdge_congr hag ⟨hs, hsk.1⟩
      ⟨(h.hT.par_spec hs hsu).1, par_subset_of_ssubset hkH hsk⟩).1
      (h.cons s hs (lt_of_lt_of_le hsk hkt.1))

lemma MergeHyp.relV_kid {t : Finset V} {χ : Config V b} (h : MergeHyp HT leftT p t χ)
    (hc : 1 < t.card) {cc : Bool} {u : CV V w b}
    (hu : carC HT u ∈ subT HT (kid leftT t cc))
    (hr : RelV HT (sel HT (subT HT t) fun _ => χ) u) :
    RelV HT (sel HT (subT HT (kid leftT t cc)) fun _ => χ) u := by
  rcases u with ⟨a, o, i, d⟩ | ⟨z, o, i, d⟩
  · exact hr
  · have hz : z.host HT ∈ subT HT (kid leftT t cc) := hu
    simp only [RelV] at hr ⊢
    rcases hr with hr | hr
    · exact Or.inl ((h.harc_kid hc (Or.inl hz)).1 hr)
    · exact Or.inr ((h.harc_kid hc (Or.inr hz)).1 hr)

omit [DecidableRel G.Adj] in
/-- A combination at `t` passing the consistency test below `t` is the restriction of choices
satisfying the hypotheses of the merge (the gluing of `dp_step`). -/
lemma exists_glued (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) (ET : ClassEnc G HT leftT w) {c : Config V b} {σs : Bool → St V w b}
    (hcc : c = sel HT {t} fun _ => c) (hloc : c.LocOK HT p t)
    (hR : 1 < t.card → ∀ cc, σs cc ∈ Real HT p ET (kid leftT t cc))
    (hcons : 1 < t.card → ∀ cc, (glue HT leftT t c σs).ConsEdge (kid leftT t cc)) :
    ∃ χ, MergeHyp HT leftT p t χ ∧ (sel HT {t} fun _ => χ) = c ∧
      (1 < t.card → (fun cc => stateOf HT p ET (kid leftT t cc) χ) = σs) := by
  by_cases hc : 1 < t.card
  · have hR' : ∀ cc, ∃ χ', SubOK HT p ET (kid leftT t cc) χ' ∧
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
        have h1 := hcons hc cc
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
    exact ⟨χ, ⟨hT, hl, ht, hloc', hcons'⟩, hF5, fun _ => hσs⟩
  · have hsub := subT_leaf hT ht hc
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
    exact ⟨c, ⟨hT, hl, ht, hloc', hcons'⟩, hcc.symm, fun h' => absurd h' hc⟩

omit [DecidableRel G.Adj] in
lemma mem_vertsQ (ET : ClassEnc G HT leftT w) {t : Finset V} {χ : Config V b}
    (h : MergeHyp HT leftT p t χ) {c : Config V b} {σs : Bool → St V w b}
    (hsel : (sel HT {t} fun _ => χ) = c)
    (hσ : 1 < t.card → (fun cc => stateOf HT p ET (kid leftT t cc) χ) = σs)
    {u : CV V w b} (hb : u ∈ MGraph.bset (Bt (carC HT) t) (Bk leftT (carC HT) t))
    (hr : RelV HT (sel HT (subT HT t) fun _ => χ) u) : u ∈ vertsQ HT leftT p t c σs := by
  unfold vertsQ
  rcases hb with hb | ⟨cc, hc, hb⟩
  · have := h.mem_range_dec hb hr
    rw [hsel] at this
    obtain ⟨i, rfl⟩ := this
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  · have hk := h.toKid hc cc
    have hkH := (kid_spec h.hT h.hl h.ht hc cc).1
    have hu' : carC HT u ∈ subT HT (kid leftT t cc) := by
      rw [hb]
      exact ⟨hkH, subset_rfl⟩
    have := hk.mem_range_dec hb (h.relV_kid hc hu' hr)
    have hloc : (σs cc).loc = sel HT {kid leftT t cc} fun _ => χ := by
      rw [← hσ hc]
      rfl
    rw [← hloc] at this
    obtain ⟨i, rfl⟩ := this
    rw [ite_eq_left hc]
    cases cc
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

/-! ### The auxiliary graphs live on the vertex sets -/

variable (ET : ClassEnc G HT leftT w)

/-- **Claim 6.7, the graph `L` for `𝒫_t`.**  For a combination enumerated at `t` (a local choice
at `t` and table entries at the children) that passes the consistency test at the edges below
`t`, every arc of `L` is a loop without marks or joins two positions of `vertsH`. -/
theorem mergeH_arc (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) {c : Config V b} {σs : Bool → St V w b} (hc : c ∈ LocalChoices HT p t)
    (hR : 1 < t.card → ∀ cc, σs cc ∈ dpTab HT leftT p ET (kid leftT t cc))
    (hcons : 1 < t.card → ∀ cc, (glue HT leftT t c σs).ConsEdge (kid leftT t cc))
    {u v : Pos V} {j : ℕ} (huv : mergeH HT leftT t c σs u v j) :
    (u = v ∧ j = 0) ∨ (u ∈ vertsH HT leftT p t ∧ v ∈ vertsH HT leftT p t) := by
  obtain ⟨hcc, -, hloc⟩ := hc
  have hR' : 1 < t.card → ∀ cc, σs cc ∈ Real HT p ET (kid leftT t cc) := fun hc' cc => by
    rw [← dpTab_eq ET hT hl _ (kid_spec hT hl ht hc' cc).1]
    exact hR hc' cc
  obtain ⟨χ, h, hsel, hσ⟩ := exists_glued hT hl ht ET hcc hloc hR' hcons
  have hM : mergeH HT leftT t c σs =
      mergeH HT leftT t (sel HT {t} fun _ => χ) fun cc => stateOf HT p ET (kid leftT t cc) χ := by
    rw [hsel]
    by_cases hc' : 1 < t.card
    · rw [hσ hc']
    · exact mergeH_leaf hc' c σs _
  rw [hM, ← h.auxH_eq ET] at huv
  have hP : ∀ u v j, hG (sel HT (subT HT t) fun _ => χ) u v j → u ∈ Jt HT (Pos.host HT) t →
      v ∈ Jt HT (Pos.host HT) t → u ∈ {z : Pos V | z.Valid HT p} ∧ v ∈ {z : Pos V | z.Valid HT p} := by
    rintro u v j ⟨-, hh⟩ hu hv
    have hu' : u.host HT ∈ subT HT t := hu
    have hv' : v.host HT ∈ subT HT t := hv
    rcases hh with hh | hh
    · obtain ⟨a1, a2⟩ := h.harc_act hh hu' hv'
      exact ⟨h.tidy.1 u a1, h.tidy.1 v a2⟩
    · obtain ⟨a1, a2⟩ := h.harc_act hh hv' hu'
      exact ⟨h.tidy.1 u a2, h.tidy.1 v a1⟩
  rcases MGraph.auxL_arc h.splitH hP huv with hl' | ⟨hub, huP, hvb, hvP⟩
  · exact Or.inl hl'
  · exact Or.inr ⟨mem_vertsH hub huP, mem_vertsH hvb hvP⟩

/-- **Claim 6.7, the graphs `L` for the comparison graphs.**  For the same combinations, every arc
of `L` is a loop without marks or joins two incidences of `vertsQ`. -/
theorem mergeQ_arc (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) {c : Config V b} {σs : Bool → St V w b} (hc : c ∈ LocalChoices HT p t)
    (hR : 1 < t.card → ∀ cc, σs cc ∈ dpTab HT leftT p ET (kid leftT t cc))
    (hcons : 1 < t.card → ∀ cc, (glue HT leftT t c σs).ConsEdge (kid leftT t cc))
    (e : Bool) {u v : CV V w b} {j : ℕ} (huv : mergeQ HT leftT ET t c σs e u v j) :
    (u = v ∧ j = 0) ∨ (u ∈ vertsQ HT leftT p t c σs ∧ v ∈ vertsQ HT leftT p t c σs) := by
  obtain ⟨hcc, -, hloc⟩ := hc
  have hR' : 1 < t.card → ∀ cc, σs cc ∈ Real HT p ET (kid leftT t cc) := fun hc' cc => by
    rw [← dpTab_eq ET hT hl _ (kid_spec hT hl ht hc' cc).1]
    exact hR hc' cc
  obtain ⟨χ, h, hsel, hσ⟩ := exists_glued hT hl ht ET hcc hloc hR' hcons
  have hM : mergeQ HT leftT ET t c σs e =
      mergeQ HT leftT ET t (sel HT {t} fun _ => χ)
        (fun cc => stateOf HT p ET (kid leftT t cc) χ) e := by
    rw [hsel]
    by_cases hc' : 1 < t.card
    · rw [hσ hc']
    · rw [mergeQ_leaf hc' c σs (fun cc => stateOf HT p ET (kid leftT t cc) χ) ET]
  rw [hM, ← h.auxQ_eq ET e (fun _ _ _ _ _ => Iff.rfl)] at huv
  have hP : ∀ u v j, cmpGraph ET (sel HT (subT HT t) fun _ => χ) e u v j →
      u ∈ Jt HT (carC HT) t → v ∈ Jt HT (carC HT) t →
      u ∈ {x : CV V w b | RelV HT (sel HT (subT HT t) fun _ => χ) x} ∧
        v ∈ {x : CV V w b | RelV HT (sel HT (subT HT t) fun _ => χ) x} :=
    fun _ _ _ hA _ _ => cmp_rel ET hA
  rcases MGraph.auxL_arc (h.splitQ ET e) hP huv with hl' | ⟨hub, huP, hvb, hvP⟩
  · exact Or.inl hl'
  · exact Or.inr ⟨mem_vertsQ ET h hsel hσ hub huP, mem_vertsQ ET h hsel hσ hvb hvP⟩

/-- **The cost of a merge (Claim 6.7).**  For every combination enumerated at `t` that passes the
consistency test at the edges below `t`, the auxiliary graphs `L` live on `B × {0, 1}` for sets
`B` of at most `18p + 3` positions and at most `144ξ` incidences: every other arc is a loop
without marks.  So the walks used by the merge are walks inside these sets
(`MGraph.walk_iff_restrict`, `MGraph.walk_stay`), computed by transitive closures on `O(ξ)`
vertices. -/
theorem merge_small (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {t : Finset V}
    (ht : t ∈ HT) {c : Config V b} {σs : Bool → St V w b} (hc : c ∈ LocalChoices HT p t)
    (hR : 1 < t.card → ∀ cc, σs cc ∈ dpTab HT leftT p ET (kid leftT t cc))
    (hcons : 1 < t.card → ∀ cc, (glue HT leftT t c σs).ConsEdge (kid leftT t cc)) :
    (vertsH HT leftT p t).card ≤ 18 * p + 3 ∧
      (vertsQ HT leftT p t c σs).card ≤ 144 * ((p + 1) * (w + b + 1)) ∧
      (∀ u v j, mergeH HT leftT t c σs u v j →
        (u = v ∧ j = 0) ∨ (u ∈ vertsH HT leftT p t ∧ v ∈ vertsH HT leftT p t)) ∧
      ∀ e u v j, mergeQ HT leftT ET t c σs e u v j →
        (u = v ∧ j = 0) ∨ (u ∈ vertsQ HT leftT p t c σs ∧ v ∈ vertsQ HT leftT p t c σs) :=
  ⟨card_vertsH_le hT hl t, card_vertsQ_le_xi hT hl t c σs,
    fun _ _ _ huv => mergeH_arc ET hT hl ht hc hR hcons huv,
    fun e _ _ _ huv => mergeQ_arc ET hT hl ht hc hR hcons e huv⟩

end Config

end CwApprox
