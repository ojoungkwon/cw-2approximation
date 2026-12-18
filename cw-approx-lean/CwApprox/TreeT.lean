import CwApprox.Compare
import CwApprox.ClassEnc

/-!
# The input layout as an encoded tree

A layout (a hierarchy `H` of clusters) is a rooted tree whose arcs go from `par v` to `v`; the
depth of a cluster is the number of clusters strictly containing it.  A class encoding on a
layout with ordered children (Lemma 6.2) is an encoding in the sense of `Enc`, and the generic
labels `LabRel` and adjacency values `AdjVal` are those of the class encoding.
-/

open Finset Relation

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arcs of a layout: from `par v` to `v`. -/
def hArc (H : Finset (Finset V)) (u v : Finset V) : Prop :=
  v ∈ H ∧ v ≠ univ ∧ IsHier.par H v = u

/-- The depth of a cluster: the number of clusters strictly containing it. -/
def hDepth (H : Finset (Finset V)) (v : Finset V) : ℕ := (H.filter (v ⊂ ·)).card

variable {H : Finset (Finset V)}

lemma par_subset_of_ssubset {v M : Finset V} (hM : M ∈ H) (h : v ⊂ M) : IsHier.par H v ⊆ M :=
  Finset.inf_le (f := id) (mem_filter.2 ⟨hM, h⟩)

lemma hDepth_par (hH : IsHier univ H) {v : Finset V} (hv : v ∈ H) (hvu : v ≠ univ) :
    hDepth H v = hDepth H (IsHier.par H v) + 1 := by
  unfold hDepth
  have hpH := (hH.par_spec hv hvu).1
  have hvp := hH.ssubset_par hv hvu
  have : H.filter (v ⊂ ·) = insert (IsHier.par H v) (H.filter (IsHier.par H v ⊂ ·)) := by
    ext M
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hM, hvM⟩
      have := par_subset_of_ssubset hM hvM
      by_cases e : M = IsHier.par H v
      · exact Or.inl e
      · exact Or.inr ⟨hM, Finset.ssubset_iff_subset_ne.2 ⟨this, fun e' => e e'.symm⟩⟩
    · rintro (rfl | ⟨hM, hpM⟩)
      · exact ⟨hpH, hvp⟩
      · exact ⟨hM, hvp.trans hpM⟩
  rw [this, card_insert_of_notMem]
  simp

/-- A layout as a rooted tree. -/
def treeOf (hH : IsHier univ H) : RTree (Finset V) where
  arc := hArc H
  depth := hDepth H
  depth_arc := by
    rintro u v ⟨hv, hvu, rfl⟩
    exact hDepth_par hH hv hvu
  in_unique := by
    rintro u u' v ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; rfl

variable {left : Finset V → Finset V}

omit [Fintype V] in
lemma OrderedChildren.left_ne (hl : OrderedChildren H left) {u : Finset V} (hu : u ∈ H)
    (hc : 1 < u.card) : u \ left u ≠ left u := by
  intro e
  obtain ⟨y, hy⟩ := (hl u hu hc).2.2.2.1
  have : y ∈ u \ left u := by rw [e]; exact hy
  exact (mem_sdiff.1 this).2 hy

lemma OrderedChildren.left_ssubset (hl : OrderedChildren H left) {u : Finset V} (hu : u ∈ H)
    (hc : 1 < u.card) : left u ⊂ u := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨(hl u hu hc).2.2.1, fun e => ?_⟩
  obtain ⟨y, hy⟩ := (hl u hu hc).2.2.2.2
  rw [e] at hy
  simp at hy

omit [Fintype V] in
lemma OrderedChildren.right_ssubset (hl : OrderedChildren H left) {u : Finset V} (hu : u ∈ H)
    (hc : 1 < u.card) : u \ left u ⊂ u := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun e => ?_⟩
  obtain ⟨y, hy⟩ := (hl u hu hc).2.2.2.1
  have h1 : y ∈ u := (hl u hu hc).2.2.1 hy
  rw [← e] at h1
  exact (mem_sdiff.1 h1).2 hy

/-- The children of an internal cluster are its left and right child. -/
lemma hArc_child (hH : IsHier univ H) (hl : OrderedChildren H left) {u v : Finset V}
    (h : hArc H u v) : u ∈ H ∧ 1 < u.card ∧ v ⊂ u ∧ (v = left u ∨ v = u \ left u) := by
  obtain ⟨hv, hvu, rfl⟩ := h
  have hpH := (hH.par_spec hv hvu).1
  have hvp := hH.ssubset_par hv hvu
  have hc : 1 < (IsHier.par H v).card := by
    have := hH.card_pos hv
    have := card_lt_card hvp
    omega
  refine ⟨hpH, hc, hvp, ?_⟩
  rcases sub_child hH hl hpH hc hv hvp with h | h
  · left
    by_contra hne
    have hs : v ⊂ left (IsHier.par H v) := Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩
    have := par_subset_of_ssubset (hl _ hpH hc).1 hs
    exact (hl.left_ssubset hpH hc).2 this
  · right
    by_contra hne
    have hs : v ⊂ IsHier.par H v \ left (IsHier.par H v) :=
      Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩
    have := par_subset_of_ssubset (hl _ hpH hc).2.1 hs
    exact (hl.right_ssubset hpH hc).2 this

lemma hArc_left (hH : IsHier univ H) (hl : OrderedChildren H left) {u : Finset V} (hu : u ∈ H)
    (hc : 1 < u.card) : hArc H u (left u) := by
  obtain ⟨hlH, hrH, -, -, -⟩ := hl u hu hc
  refine ⟨hlH, fun e => (hl.left_ssubset hu hc).2 (e ▸ subset_univ u), ?_⟩
  exact hH.par_child hu hlH hrH disjoint_sdiff (hl.union hu hc)

lemma hArc_right (hH : IsHier univ H) (hl : OrderedChildren H left) {u : Finset V} (hu : u ∈ H)
    (hc : 1 < u.card) : hArc H u (u \ left u) := by
  obtain ⟨hlH, hrH, -, -, -⟩ := hl u hu hc
  refine ⟨hrH, fun e => (hl.right_ssubset hu hc).2 (e ▸ subset_univ u), ?_⟩
  exact hH.par_child_right hu hlH hrH disjoint_sdiff (hl.union hu hc)

lemma hArc_singleton_leaf (hH : IsHier univ H) (x : V) : IsLeafOf (hArc H) ({x} : Finset V) := by
  rintro c ⟨hc, hcu, hp⟩
  have hvp := hH.ssubset_par hc hcu
  rw [hp] at hvp
  obtain ⟨y, hy⟩ := hH.nonempty c hc
  have := hvp.1 hy
  rw [mem_singleton] at this
  subst this
  have : c = {y} := Finset.eq_of_subset_of_card_le (fun z hz => hvp.1 hz)
    (by rw [card_singleton]; exact hH.card_pos hc)
  exact hvp.2 (this ▸ subset_rfl)

/-- A chosen element of a nonempty set. -/
noncomputable def pick [Nonempty V] (t : Finset V) : V :=
  if h : t.Nonempty then h.choose else Classical.arbitrary V

omit [Fintype V] [DecidableEq V] in
lemma pick_singleton [Nonempty V] (x : V) : pick ({x} : Finset V) = x := by
  unfold pick
  rw [dite_eq_left (singleton_nonempty x)]
  exact mem_singleton.1 (singleton_nonempty x).choose_spec

variable {G : SimpleGraph V} [DecidableRel G.Adj] {w : ℕ}

/-- A class encoding as an encoding on the tree of the layout. -/
noncomputable def encOf [Nonempty V] (left : Finset V → Finset V) (E : ClassEnc G H left w) :
    Enc (Finset V) (Fin w) where
  lab t := E.lab t (pick t)
  φ u c := E.φ u (decide (c = left u))
  left u c := c = left u
  M u := E.M u

variable [Nonempty V] (E : ClassEnc G H left w)

omit [DecidableRel G.Adj] in
lemma labRel_of (hH : IsHier univ H) (hl : OrderedChildren H left) {u X : Finset V} {i : Fin w}
    (h : LabRel (hArc H) (encOf left E) u X i) : ∀ x, X = {x} → x ∈ u ∧ i = E.lab u x := by
  induction h with
  | @base X hX =>
    rintro x rfl
    exact ⟨mem_singleton_self x, by simp [encOf, pick_singleton]⟩
  | @step u c X i huc hc ih =>
    rintro x rfl
    obtain ⟨hxc, rfl⟩ := ih x rfl
    obtain ⟨huH, hcard, hcu, hch⟩ := hArc_child hH hl huc
    have hxu : x ∈ u := hcu.1 hxc
    refine ⟨hxu, ?_⟩
    rw [E.cons u huH hcard x hxu]
    rcases hch with rfl | rfl
    · simp [encOf, childOf, hxc]
    · have hxl : x ∉ left u := (mem_sdiff.1 hxc).2
      simp [encOf, childOf, hxl, hl.left_ne huH hcard]

omit [DecidableRel G.Adj] in
lemma labRel_of_mem (hH : IsHier univ H) (hl : OrderedChildren H left) :
    ∀ u ∈ H, ∀ x ∈ u, LabRel (hArc H) (encOf left E) u {x} (E.lab u x) := by
  intro u hu
  induction u using Finset.strongInduction with
  | H u ih =>
  intro x hxu
  by_cases hc : 1 < u.card
  · have hch : childOf left u x ∈ H ∧ childOf left u x ⊂ u ∧ x ∈ childOf left u x ∧
        hArc H u (childOf left u x) := by
      unfold childOf
      split_ifs with hxl
      · exact ⟨(hl u hu hc).1, hl.left_ssubset hu hc, hxl, hArc_left hH hl hu hc⟩
      · exact ⟨(hl u hu hc).2.1, hl.right_ssubset hu hc, mem_sdiff.2 ⟨hxu, hxl⟩,
          hArc_right hH hl hu hc⟩
    obtain ⟨h1, h2, h3, h4⟩ := hch
    have := LabRel.step (E := encOf left E) h4 (ih _ h2 h1 x h3)
    rw [E.cons u hu hc x hxu]
    convert this using 2
    unfold childOf
    split_ifs with hxl
    · simp [hxl, encOf]
    · have : u \ left u ≠ left u := hl.left_ne hu hc
      simp [hxl, this, encOf]
  · have : u = {x} := by
      have := hH.card_pos hu
      obtain ⟨y, rfl⟩ := card_eq_one.1 (by omega : u.card = 1)
      rw [mem_singleton.1 hxu]
    subst this
    have := LabRel.base (E := encOf left E) (hArc_singleton_leaf hH x)
    simpa [encOf, pick_singleton] using this

omit [DecidableRel G.Adj] in
/-- The adjacency values of the encoding on the input layout are those of `G`. -/
lemma adjVal_of_iff (hH : IsHier univ H) (hl : OrderedChildren H left) {x y : V} (hxy : x ≠ y)
    (e : Bool) : AdjVal (hArc H) (encOf left E) {x} {y} e ↔ (G.Adj x y ↔ e = true) := by
  constructor
  · rintro ⟨u, cL, cR, i, j, h1, h2, h3, h4, h5, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
    · obtain ⟨hxL, rfl⟩ := labRel_of E hH hl k1 x rfl
      obtain ⟨hyR, rfl⟩ := labRel_of E hH hl k2 y rfl
      obtain ⟨huH, hc, -, -⟩ := hArc_child hH hl h1
      have e3 : cL = left u := h3
      subst e3
      obtain ⟨-, -, -, hR⟩ := hArc_child hH hl h2
      have e4 : cR = u \ left u := hR.resolve_left h4
      subst e4
      rw [E.edges u huH hc x hxL y hyR]
      simp only [encOf] at h5
      rw [h5]
    · obtain ⟨hyL, rfl⟩ := labRel_of E hH hl k1 y rfl
      obtain ⟨hxR, rfl⟩ := labRel_of E hH hl k2 x rfl
      obtain ⟨huH, hc, -, -⟩ := hArc_child hH hl h1
      have e3 : cL = left u := h3
      subst e3
      obtain ⟨-, -, -, hR⟩ := hArc_child hH hl h2
      have e4 : cR = u \ left u := hR.resolve_left h4
      subst e4
      rw [G.adj_comm, E.edges u huH hc y hyL x hxR]
      simp only [encOf] at h5
      rw [h5]
  · intro hadj
    obtain ⟨t, ht, hc, hxt, hyt, hmin⟩ := exists_lca hH hl hxy
    have hside := (hmin t ht hxt hyt).2
    have hL := hArc_left hH hl ht hc
    have hR := hArc_right hH hl ht hc
    rcases hside with ⟨hxl, hyr⟩ | ⟨hyl, hxr⟩
    · refine ⟨t, left t, t \ left t, E.lab (left t) x, E.lab (t \ left t) y, hL, hR, rfl,
        hl.left_ne ht hc, ?_, Or.inl ⟨labRel_of_mem E hH hl _ (hl t ht hc).1 x hxl,
          labRel_of_mem E hH hl _ (hl t ht hc).2.1 y hyr⟩⟩
      have := E.edges t ht hc x hxl y hyr
      simp only [encOf]
      cases e <;> cases h : E.M t (E.lab (left t) x) (E.lab (t \ left t) y) <;> simp_all
    · refine ⟨t, left t, t \ left t, E.lab (left t) y, E.lab (t \ left t) x, hL, hR, rfl,
        hl.left_ne ht hc, ?_, Or.inr ⟨labRel_of_mem E hH hl _ (hl t ht hc).1 y hyl,
          labRel_of_mem E hH hl _ (hl t ht hc).2.1 x hxr⟩⟩
      have := E.edges t ht hc y hyl x hxr
      rw [G.adj_comm] at hadj
      simp only [encOf]
      cases e <;> cases h : E.M t (E.lab (left t) y) (E.lab (t \ left t) x) <;> simp_all

end CwApprox
