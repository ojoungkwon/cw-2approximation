import CwApprox.PortLayout

/-!
# Local choices representing a layout (Claim 6.4, `⇐`)

Let `U` be a layout of `G` (clusters `HU`) with a placement `π` on `T` (clusters `HT`, ordered
children `leftT`).  Number the nodes of `U` placed at each node of `T` by `ι` (injectively, below
`3p + 1`) and the edges of `U` routed through each edge of `T` by `κ` (injectively, below `p`).

The route of the edge of `U` above `u` runs in `T` from `a = π(par u)` up to the lowest common
ancestor `ℓ` of `a` and `c = π u` and down to `c`.  At each node `r` of the route it enters at
`Apos u r` (the target of `par u` if `r = a`, otherwise the port towards `a`) and leaves at
`Cpos u r` (the target of `u` if `r = c`, otherwise the port towards `c`); the local arc
`Apos u r → Cpos u r` joins them.  Successive nodes are joined through matched ports.  This file
defines these local choices (`buildCfg`) and checks the local conditions and consistency
(`buildCfg_valid`).
-/

open Finset Relation

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `U` routed through the edge of `T` above `t`. -/
def crossSet (HU : Finset (Finset V)) (π : Finset V → Finset V) (t : Finset V) :
    Finset (Finset V) :=
  (HU.erase univ).filter fun u => ¬ (π u ⊆ t ↔ π (IsHier.par HU u) ⊆ t)

/-- The child of `r` containing `s`. -/
def toward (leftT : Finset V → Finset V) (r s : Finset V) : Finset V :=
  if s ⊆ leftT r then leftT r else r \ leftT r

open Classical in
/-- The smallest cluster of `T` containing `a ∪ c`. -/
noncomputable def lcaT (HT : Finset (Finset V)) (a c : Finset V) : Finset V :=
  if h : ∃ ℓ ∈ HT, a ∪ c ⊆ ℓ ∧ ∀ r ∈ HT, a ∪ c ⊆ r → ℓ ⊆ r then h.choose else univ

section TreeFacts

variable {HT : Finset (Finset V)} {leftT : Finset V → Finset V}

lemma lcaT_spec (hT : IsHier univ HT) {a c : Finset V} (ha : a ∈ HT) :
    lcaT HT a c ∈ HT ∧ a ∪ c ⊆ lcaT HT a c ∧ ∀ r ∈ HT, a ∪ c ⊆ r → lcaT HT a c ⊆ r := by
  have hex : ∃ ℓ ∈ HT, a ∪ c ⊆ ℓ ∧ ∀ r ∈ HT, a ∪ c ⊆ r → ℓ ⊆ r := by
    have hne : (HT.filter fun r => a ∪ c ⊆ r).Nonempty :=
      ⟨univ, mem_filter.2 ⟨hT.top_mem, subset_univ _⟩⟩
    obtain ⟨ℓ, hℓ, hmin⟩ := exists_min_image _ Finset.card hne
    obtain ⟨hℓH, hℓac⟩ := mem_filter.1 hℓ
    refine ⟨ℓ, hℓH, hℓac, fun r hr hacr => ?_⟩
    obtain ⟨x, hx⟩ := hT.nonempty a ha
    rcases hT.nested_of_mem hℓH hr (hℓac (mem_union_left _ hx)) (hacr (mem_union_left _ hx))
      with h | h
    · exact h
    · have := hmin r (mem_filter.2 ⟨hr, hacr⟩)
      rw [Finset.eq_of_subset_of_card_le h this]
  unfold lcaT
  rw [dite_eq_left hex]
  exact hex.choose_spec

lemma toward_spec (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {r s : Finset V}
    (hr : r ∈ HT) (hs : s ∈ HT) (hsr : s ⊂ r) :
    toward leftT r s ∈ HT ∧ s ⊆ toward leftT r s ∧ toward leftT r s ⊂ r ∧
      hArc HT r (toward leftT r s) := by
  have hc : 1 < r.card := lt_of_le_of_lt (hT.card_pos hs) (card_lt_card hsr)
  unfold toward
  split_ifs with h
  · exact ⟨(hl r hr hc).1, h, hl.left_ssubset hr hc, hArc_left hT hl hr hc⟩
  · rcases sub_child hT hl hr hc hs hsr with h' | h'
    · exact absurd h' h
    · exact ⟨(hl r hr hc).2.1, h', hl.right_ssubset hr hc, hArc_right hT hl hr hc⟩

lemma toward_eq (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {r d s : Finset V}
    (hrd : hArc HT r d) (hs : s.Nonempty) (hsd : s ⊆ d) : toward leftT r s = d := by
  obtain ⟨hr, hc, -, hd⟩ := hArc_child hT hl hrd
  unfold toward
  rcases hd with rfl | rfl
  · rw [ite_eq_left hsd]
  · have : ¬ s ⊆ leftT r := by
      obtain ⟨x, hx⟩ := hs
      intro h
      exact (mem_sdiff.1 (hsd hx)).2 (h hx)
    rw [ite_eq_right this]

end TreeFacts

section Build

variable (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (HU : Finset (Finset V))
  (π : Finset V → Finset V) (ι : Finset V → ℕ) (κ : Finset V → Finset V → ℕ)

/-- The node of `T` where the route of the edge above `u` starts: `a = π(par u)`. -/
def aU (u : Finset V) : Finset V := π (IsHier.par HU u)

/-- `r` lies on the route of the edge above `u`. -/
def OnRoute (u r : Finset V) : Prop :=
  r ∈ HT ∧ (aU HU π u ⊆ r ∨ π u ⊆ r) ∧ r ⊆ lcaT HT (aU HU π u) (π u)

/-- Where the route of the edge above `u` enters the node `r`. -/
def Apos (u r : Finset V) : Pos V :=
  if r = aU HU π u then .tgt r (ι (IsHier.par HU u))
  else if aU HU π u ⊆ r then
    .up (toward leftT r (aU HU π u)) (κ (toward leftT r (aU HU π u)) u)
  else .lo r (κ r u)

/-- Where the route of the edge above `u` leaves the node `r`. -/
def Cpos (u r : Finset V) : Pos V :=
  if r = π u then .tgt r (ι u)
  else if π u ⊆ r then .up (toward leftT r (π u)) (κ (toward leftT r (π u)) u)
  else .lo r (κ r u)

open Classical in
/-- The node of `U` represented by a target position. -/
noncomputable def uOf : Pos V → Finset V
  | .tgt r i => if h : ∃ u ∈ HU, π u = r ∧ ι u = i then h.choose else univ
  | _ => univ

/-- The hypotheses of the construction. -/
structure BuildHyp (p : ℕ) : Prop where
  hT : IsHier univ HT
  hl : OrderedChildren HT leftT
  hU : IsHier univ HU
  place : IsPlacement HT HU π
  ι_lt : ∀ u ∈ HU, ι u < 3 * p + 1
  ι_inj : ∀ u ∈ HU, ∀ u' ∈ HU, π u = π u' → ι u = ι u' → u = u'
  κ_lt : ∀ t ∈ HT, ∀ u, u ∈ crossSet HU π t → κ t u < p
  κ_inj : ∀ t u u', u ∈ crossSet HU π t → u' ∈ crossSet HU π t → κ t u = κ t u' → u = u'

open Classical in
/-- The local choices representing `U` with the class encoding `E`. -/
noncomputable def buildCfg [Nonempty V] {G : SimpleGraph V} {leftU : Finset V → Finset V} {b : ℕ}
    (E : ClassEnc G HU leftU b) : Config V b where
  act
    | .tgt r i => ∃ u ∈ HU, π u = r ∧ ι u = i
    | .lo t i => t ∈ HT ∧ t ≠ univ ∧ ∃ u ∈ crossSet HU π t, κ t u = i
    | .up t i => t ∈ HT ∧ t ≠ univ ∧ ∃ u ∈ crossSet HU π t, κ t u = i
  loc z z' := ∃ u ∈ HU, u ≠ univ ∧ ∃ r, OnRoute HT HU π u r ∧ z = Apos leftT HU π ι κ u r ∧
    z' = Cpos leftT π ι κ u r
  out
    | .tgt _ _ => False
    | .lo t i => ∃ u ∈ crossSet HU π t, κ t u = i ∧ aU HU π u ⊆ t
    | .up t i => ∃ u ∈ crossSet HU π t, κ t u = i ∧ π u ⊆ t
  isLeft z z' := ∃ u ∈ HU, 1 < u.card ∧ z = .tgt (π u) (ι u) ∧
    z' = Cpos leftT π ι κ (leftU u) (π u)
  φ z z' := E.φ (uOf HU π ι z)
    (decide (z' = Cpos leftT π ι κ (leftU (uOf HU π ι z)) (π (uOf HU π ι z))))
  M z := E.M (uOf HU π ι z)
  lab z := E.lab (uOf HU π ι z) (pick (uOf HU π ι z))

variable {HT leftT HU π ι κ} {p : ℕ} (h : BuildHyp HT leftT HU π ι κ p)
include h

lemma BuildHyp.mem_cross {t u : Finset V} :
    u ∈ crossSet HU π t ↔ u ∈ HU ∧ u ≠ univ ∧ ¬ (π u ⊆ t ↔ aU HU π u ⊆ t) := by
  unfold crossSet aU
  rw [mem_filter, mem_erase]
  tauto

/-- The basic facts on a route. -/
lemma BuildHyp.route_basic {u : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) :
    IsHier.par HU u ∈ HU ∧ aU HU π u ∈ HT ∧ π u ∈ HT ∧ lcaT HT (aU HU π u) (π u) ∈ HT ∧
    aU HU π u ⊆ lcaT HT (aU HU π u) (π u) ∧ π u ⊆ lcaT HT (aU HU π u) (π u) ∧
    ∀ d ∈ HT, d ⊂ lcaT HT (aU HU π u) (π u) → ¬ (aU HU π u ⊆ d ∧ π u ⊆ d) := by
  have hp := (h.hU.par_spec hu hne).1
  have ha : aU HU π u ∈ HT := h.place.1 _ hp
  obtain ⟨hℓ, hac, hmin⟩ := lcaT_spec h.hT (c := π u) ha
  refine ⟨hp, ha, h.place.1 u hu, hℓ, fun x hx => hac (mem_union_left _ hx),
    fun x hx => hac (mem_union_right _ hx), fun d hd hdℓ ⟨h1, h2⟩ => ?_⟩
  exact hdℓ.2 (hmin d hd (union_subset h1 h2))

lemma BuildHyp.onRoute_a {u : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) :
    OnRoute HT HU π u (aU HU π u) := by
  obtain ⟨-, ha, -, -, haℓ, -, -⟩ := h.route_basic hu hne
  exact ⟨ha, Or.inl subset_rfl, haℓ⟩

lemma BuildHyp.onRoute_c {u : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) :
    OnRoute HT HU π u (π u) := by
  obtain ⟨-, -, hc, -, -, hcℓ, -⟩ := h.route_basic hu hne
  exact ⟨hc, Or.inr subset_rfl, hcℓ⟩

/-- The nodes of a crossed edge lie on the route. -/
lemma BuildHyp.cross_route {t u : Finset V} (ht : t ∈ HT) (hu : u ∈ crossSet HU π t) :
    t ≠ univ ∧ OnRoute HT HU π u t ∧ t ⊂ lcaT HT (aU HU π u) (π u) ∧
      OnRoute HT HU π u (IsHier.par HT t) ∧ hArc HT (IsHier.par HT t) t := by
  obtain ⟨huH, hne, hcr⟩ := h.mem_cross.1 hu
  obtain ⟨-, ha, hc, hℓ, haℓ, hcℓ, hnb⟩ := h.route_basic huH hne
  have htu : t ≠ univ := by
    rintro rfl; exact hcr ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩
  have hside : aU HU π u ⊆ t ∨ π u ⊆ t := by
    by_contra hh; push Not at hh; exact hcr ⟨fun h1 => absurd h1 hh.2, fun h1 => absurd h1 hh.1⟩
  have htℓ : t ⊂ lcaT HT (aU HU π u) (π u) := by
    have hsub : t ⊆ lcaT HT (aU HU π u) (π u) := by
      obtain ⟨x, hx1, hx2⟩ : ∃ x, x ∈ t ∧ x ∈ lcaT HT (aU HU π u) (π u) := by
        rcases hside with h1 | h1
        · obtain ⟨x, hx⟩ := h.hT.nonempty _ ha; exact ⟨x, h1 hx, haℓ hx⟩
        · obtain ⟨x, hx⟩ := h.hT.nonempty _ hc; exact ⟨x, h1 hx, hcℓ hx⟩
      rcases h.hT.nested_of_mem ht hℓ hx1 hx2 with h1 | h1
      · exact h1
      · exfalso; exact hcr ⟨fun _ => haℓ.trans h1, fun _ => hcℓ.trans h1⟩
    refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hcr ?_⟩
    rw [e]; exact ⟨fun _ => haℓ, fun _ => hcℓ⟩
  have hpt := h.hT.ssubset_par ht htu
  refine ⟨htu, ⟨ht, hside, htℓ.1⟩, htℓ, ⟨(h.hT.par_spec ht htu).1, ?_, par_subset_of_ssubset hℓ htℓ⟩,
    ⟨ht, htu, rfl⟩⟩
  rcases hside with h1 | h1
  · exact Or.inl (h1.trans hpt.1)
  · exact Or.inr (h1.trans hpt.1)

/-- The positions at the two ends of a crossed edge. -/
lemma BuildHyp.cross_pos {t u : Finset V} (ht : t ∈ HT) (hu : u ∈ crossSet HU π t) :
    (aU HU π u ⊆ t → Cpos leftT π ι κ u t = .lo t (κ t u) ∧
      Apos leftT HU π ι κ u (IsHier.par HT t) = .up t (κ t u)) ∧
    (π u ⊆ t → Apos leftT HU π ι κ u t = .lo t (κ t u) ∧
      Cpos leftT π ι κ u (IsHier.par HT t) = .up t (κ t u)) := by
  obtain ⟨-, -, hcr⟩ := h.mem_cross.1 hu
  obtain ⟨htu, -, -, -, harc⟩ := h.cross_route ht hu
  have hpt := h.hT.ssubset_par ht htu
  constructor
  · intro ha
    have hc : ¬ π u ⊆ t := fun hc => hcr ⟨fun _ => ha, fun _ => hc⟩
    have hct : t ≠ π u := fun e => hc (e ▸ subset_rfl)
    have hap : IsHier.par HT t ≠ aU HU π u := fun e => hpt.2 (e ▸ ha)
    have hne : (aU HU π u).Nonempty := h.hT.nonempty _ (h.place.1 _
      (h.hU.par_spec (h.mem_cross.1 hu).1 (h.mem_cross.1 hu).2.1).1)
    refine ⟨?_, ?_⟩
    · unfold Cpos; rw [ite_eq_right hct, ite_eq_right hc]
    · unfold Apos
      rw [ite_eq_right hap, ite_eq_left (ha.trans hpt.1), toward_eq h.hT h.hl harc hne ha]
  · intro hc
    have ha : ¬ aU HU π u ⊆ t := fun ha => hcr ⟨fun _ => ha, fun _ => hc⟩
    have hat : t ≠ aU HU π u := fun e => ha (e ▸ subset_rfl)
    have hcp : IsHier.par HT t ≠ π u := fun e => hpt.2 (e ▸ hc)
    have hne : (π u).Nonempty := h.hT.nonempty _ (h.place.1 _ (h.mem_cross.1 hu).1)
    refine ⟨?_, ?_⟩
    · unfold Apos; rw [ite_eq_right hat, ite_eq_right ha]
    · unfold Cpos
      rw [ite_eq_right hcp, ite_eq_left (hc.trans hpt.1), toward_eq h.hT h.hl harc hne hc]

/-! ### Inverting `Apos` and `Cpos` -/

lemma BuildHyp.Apos_tgt {u r r' : Finset V} {i : ℕ} (he : Apos leftT HU π ι κ u r = .tgt r' i) :
    r = aU HU π u ∧ r' = r ∧ i = ι (IsHier.par HU u) := by
  unfold Apos at he
  split_ifs at he with h1 h2
  · cases he; exact ⟨h1, rfl, rfl⟩

lemma BuildHyp.Cpos_tgt {u r r' : Finset V} {i : ℕ} (he : Cpos leftT π ι κ u r = .tgt r' i) :
    r = π u ∧ r' = r ∧ i = ι u := by
  unfold Cpos at he
  split_ifs at he with h1 h2
  · cases he; exact ⟨h1, rfl, rfl⟩

lemma BuildHyp.Apos_lo {u r t : Finset V} {i : ℕ} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) (he : Apos leftT HU π ι κ u r = .lo t i) :
    r = t ∧ u ∈ crossSet HU π t ∧ π u ⊆ t ∧ i = κ t u := by
  unfold Apos at he
  split_ifs at he with h1 h2
  cases he
  have hc : π u ⊆ r := hr.2.1.resolve_left h2
  exact ⟨rfl, h.mem_cross.2 ⟨hu, hne, fun hh => h2 (hh.1 hc)⟩, hc, rfl⟩

lemma BuildHyp.Cpos_lo {u r t : Finset V} {i : ℕ} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) (he : Cpos leftT π ι κ u r = .lo t i) :
    r = t ∧ u ∈ crossSet HU π t ∧ aU HU π u ⊆ t ∧ i = κ t u := by
  unfold Cpos at he
  split_ifs at he with h1 h2
  cases he
  have ha : aU HU π u ⊆ r := hr.2.1.resolve_right h2
  exact ⟨rfl, h.mem_cross.2 ⟨hu, hne, fun hh => h2 (hh.2 ha)⟩, ha, rfl⟩

lemma BuildHyp.Apos_up {u r t : Finset V} {i : ℕ} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) (he : Apos leftT HU π ι κ u r = .up t i) :
    IsHier.par HT t = r ∧ t ∈ HT ∧ u ∈ crossSet HU π t ∧ aU HU π u ⊆ t ∧ i = κ t u := by
  obtain ⟨-, ha, -, -, -, -, hnb⟩ := h.route_basic hu hne
  unfold Apos at he
  split_ifs at he with h1 h2
  cases he
  have hsr : aU HU π u ⊂ r := Finset.ssubset_iff_subset_ne.2 ⟨h2, fun e => h1 e.symm⟩
  obtain ⟨hdH, had, hdr, harc⟩ := toward_spec h.hT h.hl hr.1 ha hsr
  have hc : ¬ π u ⊆ toward leftT r (aU HU π u) := fun hc =>
    hnb _ hdH (lt_of_lt_of_le hdr hr.2.2) ⟨had, hc⟩
  exact ⟨harc.2.2, hdH, h.mem_cross.2 ⟨hu, hne, fun hh => hc (hh.2 had)⟩, had, rfl⟩

lemma BuildHyp.Cpos_up {u r t : Finset V} {i : ℕ} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) (he : Cpos leftT π ι κ u r = .up t i) :
    IsHier.par HT t = r ∧ t ∈ HT ∧ u ∈ crossSet HU π t ∧ π u ⊆ t ∧ i = κ t u := by
  obtain ⟨-, -, hcH, -, -, -, hnb⟩ := h.route_basic hu hne
  unfold Cpos at he
  split_ifs at he with h1 h2
  cases he
  have hsr : π u ⊂ r := Finset.ssubset_iff_subset_ne.2 ⟨h2, fun e => h1 e.symm⟩
  obtain ⟨hdH, hcd, hdr, harc⟩ := toward_spec h.hT h.hl hr.1 hcH hsr
  have ha : ¬ aU HU π u ⊆ toward leftT r (π u) := fun ha =>
    hnb _ hdH (lt_of_lt_of_le hdr hr.2.2) ⟨ha, hcd⟩
  exact ⟨harc.2.2, hdH, h.mem_cross.2 ⟨hu, hne, fun hh => ha (hh.1 hcd)⟩, hcd, rfl⟩

/-! ### Hosts, activity and distinctness -/

lemma BuildHyp.host_Apos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : (Apos leftT HU π ι κ u r).host HT = r := by
  rcases hz : Apos leftT HU π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · exact (h.Apos_tgt hz).2.1
  · exact ((h.Apos_lo hu hne hr hz).1).symm
  · exact (h.Apos_up hu hne hr hz).1

lemma BuildHyp.host_Cpos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : (Cpos leftT π ι κ u r).host HT = r := by
  rcases hz : Cpos leftT π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · exact (h.Cpos_tgt hz).2.1
  · exact ((h.Cpos_lo hu hne hr hz).1).symm
  · exact (h.Cpos_up hu hne hr hz).1

lemma BuildHyp.cross_ne_univ {t u : Finset V} (hu : u ∈ crossSet HU π t) : t ≠ univ := by
  rintro rfl
  exact (h.mem_cross.1 hu).2.2 ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩

variable [Nonempty V] {G : SimpleGraph V} {leftU : Finset V → Finset V} {b : ℕ}
  (E : ClassEnc G HU leftU b)

lemma BuildHyp.act_Apos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : (buildCfg HT leftT HU π ι κ E).act (Apos leftT HU π ι κ u r) := by
  rcases hz : Apos leftT HU π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · obtain ⟨h1, rfl, rfl⟩ := h.Apos_tgt hz
    exact ⟨_, (h.hU.par_spec hu hne).1, h1.symm, rfl⟩
  · obtain ⟨rfl, hc, -, rfl⟩ := h.Apos_lo hu hne hr hz
    exact ⟨hr.1, h.cross_ne_univ hc, u, hc, rfl⟩
  · obtain ⟨-, ht, hc, -, rfl⟩ := h.Apos_up hu hne hr hz
    exact ⟨ht, h.cross_ne_univ hc, u, hc, rfl⟩

lemma BuildHyp.act_Cpos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : (buildCfg HT leftT HU π ι κ E).act (Cpos leftT π ι κ u r) := by
  rcases hz : Cpos leftT π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · obtain ⟨h1, rfl, rfl⟩ := h.Cpos_tgt hz
    exact ⟨u, hu, h1.symm, rfl⟩
  · obtain ⟨rfl, hc, -, rfl⟩ := h.Cpos_lo hu hne hr hz
    exact ⟨hr.1, h.cross_ne_univ hc, u, hc, rfl⟩
  · obtain ⟨-, ht, hc, -, rfl⟩ := h.Cpos_up hu hne hr hz
    exact ⟨ht, h.cross_ne_univ hc, u, hc, rfl⟩

omit [Nonempty V] in
lemma BuildHyp.Apos_ne_Cpos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : Apos leftT HU π ι κ u r ≠ Cpos leftT π ι κ u r := by
  obtain ⟨hp, ha, hc, hℓ, -, -, hnb⟩ := h.route_basic hu hne
  intro e
  rcases hz : Apos leftT HU π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;> rw [hz] at e
  · obtain ⟨h1, rfl, rfl⟩ := h.Apos_tgt hz
    obtain ⟨h2, -, h3⟩ := h.Cpos_tgt e.symm
    have := h.ι_inj _ hp u hu (by rw [← h2]; exact h1.symm) h3
    exact ne_of_ssubset (h.hU.ssubset_par hu hne) this.symm
  · obtain ⟨rfl, -, h1, -⟩ := h.Apos_lo hu hne hr hz
    obtain ⟨-, -, h2, -⟩ := h.Cpos_lo hu hne hr e.symm
    exact (h.mem_cross.1 (h.Apos_lo hu hne hr hz).2.1).2.2 ⟨fun _ => h2, fun _ => h1⟩
  · obtain ⟨h1, ht, -, h2, -⟩ := h.Apos_up hu hne hr hz
    obtain ⟨-, -, -, h3, -⟩ := h.Cpos_up hu hne hr e.symm
    have hlt : t ⊂ r := h1 ▸ h.hT.ssubset_par ht (h.cross_ne_univ (h.Apos_up hu hne hr hz).2.2.1)
    exact hnb t ht (lt_of_lt_of_le hlt hr.2.2) ⟨h2, h3⟩

omit [Nonempty V] in
/-- Different routes leave a node at different positions. -/
lemma BuildHyp.Cpos_inj {w w' r : Finset V} (hw : w ∈ HU) (hwne : w ≠ univ)
    (hw' : w' ∈ HU) (hwne' : w' ≠ univ) (hr : OnRoute HT HU π w r) (hr' : OnRoute HT HU π w' r)
    (he : Cpos leftT π ι κ w r = Cpos leftT π ι κ w' r) : w = w' := by
  rcases hz : Cpos leftT π ι κ w r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;> rw [hz] at he
  · obtain ⟨h1, -, h2⟩ := h.Cpos_tgt hz
    obtain ⟨h1', -, h2'⟩ := h.Cpos_tgt he.symm
    exact h.ι_inj w hw w' hw' (h1.symm.trans h1') (h2.symm.trans h2')
  · obtain ⟨-, hc, -, h2⟩ := h.Cpos_lo hw hwne hr hz
    obtain ⟨-, hc', -, h2'⟩ := h.Cpos_lo hw' hwne' hr' he.symm
    exact h.κ_inj t w w' hc hc' (h2.symm.trans h2')
  · obtain ⟨-, -, hc, -, h2⟩ := h.Cpos_up hw hwne hr hz
    obtain ⟨-, -, hc', -, h2'⟩ := h.Cpos_up hw' hwne' hr' he.symm
    exact h.κ_inj t w w' hc hc' (h2.symm.trans h2')

/-! ### The local arcs at each position -/

lemma BuildHyp.arcs_lo {t : Finset V} {i : ℕ}
    (ha : (buildCfg HT leftT HU π ι κ E).act (.lo t i)) :
    ∃ u ∈ crossSet HU π t, κ t u = i ∧
      (∀ z, (buildCfg HT leftT HU π ι κ E).loc z (.lo t i) ↔
        aU HU π u ⊆ t ∧ z = Apos leftT HU π ι κ u t) ∧
      (∀ z', (buildCfg HT leftT HU π ι κ E).loc (.lo t i) z' ↔
        π u ⊆ t ∧ z' = Cpos leftT π ι κ u t) ∧
      ((buildCfg HT leftT HU π ι κ E).out (.lo t i) ↔ aU HU π u ⊆ t) := by
  obtain ⟨ht, -, u, hu, rfl⟩ := ha
  obtain ⟨huH, hne, hcr⟩ := h.mem_cross.1 hu
  obtain ⟨-, hrt, -, -, -⟩ := h.cross_route ht hu
  have hpos := h.cross_pos ht hu
  refine ⟨u, hu, rfl, fun z => ⟨?_, ?_⟩, fun z' => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hwne, r, hr, rfl, he⟩
    obtain ⟨rfl, hwc, haw, hi⟩ := h.Cpos_lo hw hwne hr he.symm
    have := h.κ_inj _ _ _ hu hwc hi
    subst this
    exact ⟨haw, rfl⟩
  · rintro ⟨hat, rfl⟩
    exact ⟨u, huH, hne, t, hrt, rfl, ((hpos.1 hat).1).symm⟩
  · rintro ⟨w, hw, hwne, r, hr, he, rfl⟩
    obtain ⟨rfl, hwc, hcw, hi⟩ := h.Apos_lo hw hwne hr he.symm
    have := h.κ_inj _ _ _ hu hwc hi
    subst this
    exact ⟨hcw, rfl⟩
  · rintro ⟨hct, rfl⟩
    exact ⟨u, huH, hne, t, hrt, ((hpos.2 hct).1).symm, rfl⟩
  · rintro ⟨w, hw, hi, haw⟩
    rw [h.κ_inj _ _ _ hu hw hi.symm]; exact haw
  · intro hat; exact ⟨u, hu, rfl, hat⟩

lemma BuildHyp.arcs_up {t : Finset V} {i : ℕ}
    (ha : (buildCfg HT leftT HU π ι κ E).act (.up t i)) :
    ∃ u ∈ crossSet HU π t, κ t u = i ∧
      (∀ z, (buildCfg HT leftT HU π ι κ E).loc z (.up t i) ↔
        π u ⊆ t ∧ z = Apos leftT HU π ι κ u (IsHier.par HT t)) ∧
      (∀ z', (buildCfg HT leftT HU π ι κ E).loc (.up t i) z' ↔
        aU HU π u ⊆ t ∧ z' = Cpos leftT π ι κ u (IsHier.par HT t)) ∧
      ((buildCfg HT leftT HU π ι κ E).out (.up t i) ↔ π u ⊆ t) := by
  obtain ⟨ht, -, u, hu, rfl⟩ := ha
  obtain ⟨huH, hne, hcr⟩ := h.mem_cross.1 hu
  obtain ⟨-, -, -, hrp, -⟩ := h.cross_route ht hu
  have hpos := h.cross_pos ht hu
  refine ⟨u, hu, rfl, fun z => ⟨?_, ?_⟩, fun z' => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hwne, r, hr, rfl, he⟩
    obtain ⟨hpr, -, hwc, hcw, hi⟩ := h.Cpos_up hw hwne hr he.symm
    have := h.κ_inj _ _ _ hu hwc hi
    subst this
    exact ⟨hcw, by rw [hpr]⟩
  · rintro ⟨hct, rfl⟩
    exact ⟨u, huH, hne, _, hrp, rfl, ((hpos.2 hct).2).symm⟩
  · rintro ⟨w, hw, hwne, r, hr, he, rfl⟩
    obtain ⟨hpr, -, hwc, haw, hi⟩ := h.Apos_up hw hwne hr he.symm
    have := h.κ_inj _ _ _ hu hwc hi
    subst this
    exact ⟨haw, by rw [hpr]⟩
  · rintro ⟨hat, rfl⟩
    exact ⟨u, huH, hne, _, hrp, ((hpos.1 hat).2).symm, rfl⟩
  · rintro ⟨w, hw, hi, hcw⟩
    rw [h.κ_inj _ _ _ hu hw hi.symm]; exact hcw
  · intro hct; exact ⟨u, hu, rfl, hct⟩

lemma BuildHyp.arcs_tgt {r : Finset V} {i : ℕ}
    (ha : (buildCfg HT leftT HU π ι κ E).act (.tgt r i)) :
    ∃ w ∈ HU, π w = r ∧ ι w = i ∧
      (∀ z, (buildCfg HT leftT HU π ι κ E).loc z (.tgt r i) ↔
        w ≠ univ ∧ z = Apos leftT HU π ι κ w r) ∧
      (∀ z', (buildCfg HT leftT HU π ι κ E).loc (.tgt r i) z' ↔
        ∃ c ∈ HU, c ≠ univ ∧ IsHier.par HU c = w ∧ z' = Cpos leftT π ι κ c r) := by
  obtain ⟨w, hw, rfl, rfl⟩ := ha
  refine ⟨w, hw, rfl, rfl, fun z => ⟨?_, ?_⟩, fun z' => ⟨?_, ?_⟩⟩
  · rintro ⟨w', hw', hwne', r', hr', rfl, he⟩
    obtain ⟨h1, h2, h3⟩ := h.Cpos_tgt he.symm
    have := h.ι_inj w hw w' hw' (h2.trans h1) h3
    subst this
    rw [h2] at h1
    rw [← h1] at hr'
    refine ⟨hwne', ?_⟩
    rw [h2]
  · rintro ⟨hwne, rfl⟩
    refine ⟨w, hw, hwne, π w, h.onRoute_c hw hwne, rfl, ?_⟩
    unfold Cpos; rw [ite_eq_left rfl]
  · rintro ⟨w', hw', hwne', r', hr', he, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.Apos_tgt he.symm
    have hp := (h.hU.par_spec hw' hwne').1
    have := h.ι_inj w hw _ hp (by rw [h2, h1]; rfl) h3
    refine ⟨w', hw', hwne', this.symm, ?_⟩
    rw [h2]
  · rintro ⟨c, hc, hcne, hpc, rfl⟩
    have hac : aU HU π c = π w := by unfold aU; rw [hpc]
    refine ⟨c, hc, hcne, π w, hac ▸ h.onRoute_a hc hcne, ?_, rfl⟩
    unfold Apos; rw [ite_eq_left hac.symm, hpc]

/-! ### The local conditions -/

omit [Nonempty V] in
lemma BuildHyp.onRoute_child {w c : Finset V} (hc : c ∈ HU) (hcne : c ≠ univ)
    (hpc : IsHier.par HU c = w) : OnRoute HT HU π c (π w) := by
  have hac : aU HU π c = π w := by unfold aU; rw [hpc]
  exact hac ▸ h.onRoute_a hc hcne

lemma BuildHyp.out0_iff {w : Finset V} (hw : w ∈ HU) (hlU : OrderedChildren HU leftU) :
    (buildCfg HT leftT HU π ι κ E).Out0 (.tgt (π w) (ι w)) ↔ ¬ 1 < w.card := by
  obtain ⟨w', hw', h1, h2, -, hout⟩ := h.arcs_tgt E (r := π w) (i := ι w) ⟨w, hw, rfl, rfl⟩
  have := h.ι_inj w hw w' hw' h1.symm h2.symm
  subst this
  constructor
  · intro h0 hc
    apply h0 (Cpos leftT π ι κ (leftU w) (π w))
    rw [hout]
    exact ⟨leftU w, (hlU w hw hc).1, (hArc_left h.hU hlU hw hc).2.1,
      (hArc_left h.hU hlU hw hc).2.2, rfl⟩
  · intro hc z' hz'
    rw [hout] at hz'
    obtain ⟨c, hcH, hcne, hpc, -⟩ := hz'
    exact hc (hArc_child h.hU hlU ⟨hcH, hcne, hpc⟩).2.1

lemma BuildHyp.locOK (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {r : Finset V} (hr : r ∈ HT) : (buildCfg HT leftT HU π ι κ E).LocOK HT p r where
  valid := by
    intro z hz ha
    cases z with
    | tgt r' i =>
      obtain ⟨w, hw, rfl, rfl⟩ := ha
      exact ⟨h.place.1 w hw, h.ι_lt w hw⟩
    | lo t i =>
      obtain ⟨ht, htu, u, hu, rfl⟩ := ha
      exact ⟨ht, htu, h.κ_lt t ht u hu⟩
    | up t i =>
      obtain ⟨ht, htu, u, hu, rfl⟩ := ha
      exact ⟨ht, htu, h.κ_lt t ht u hu⟩
  loc := by
    rintro z z' hz ⟨u, hu, hne, r', hr', rfl, rfl⟩
    refine ⟨h.act_Apos E hu hne hr', h.act_Cpos E hu hne hr', ?_, h.Apos_ne_Cpos hu hne hr'⟩
    rw [h.host_Cpos hu hne hr', ← hz, h.host_Apos hu hne hr']
  port := by
    intro z hz ha hp
    cases z with
    | tgt r' i => exact absurd hp id
    | lo t i =>
      obtain ⟨u, hu, -, hin, hout, hdir⟩ := h.arcs_lo E ha
      have hcr := (h.mem_cross.1 hu).2.2
      constructor
      · intro ho
        rw [hdir] at ho
        refine ⟨⟨_, (hin _).2 ⟨ho, rfl⟩, fun a' ha' => ((hin a').1 ha').2⟩, fun c hc => ?_⟩
        exact hcr ⟨fun _ => ho, fun _ => ((hout c).1 hc).1⟩
      · intro ho
        rw [hdir] at ho
        have hc : π u ⊆ t := by by_contra hc; exact hcr ⟨fun h1 => absurd h1 hc, fun h1 => absurd h1 ho⟩
        exact ⟨⟨_, (hout _).2 ⟨hc, rfl⟩, fun c' hc' => ((hout c').1 hc').2⟩,
          fun a' ha' => ho ((hin a').1 ha').1⟩
    | up t i =>
      obtain ⟨u, hu, -, hin, hout, hdir⟩ := h.arcs_up E ha
      have hcr := (h.mem_cross.1 hu).2.2
      constructor
      · intro ho
        rw [hdir] at ho
        refine ⟨⟨_, (hin _).2 ⟨ho, rfl⟩, fun a' ha' => ((hin a').1 ha').2⟩, fun c hc => ?_⟩
        exact hcr ⟨fun _ => ((hout c).1 hc).1, fun _ => ho⟩
      · intro ho
        rw [hdir] at ho
        have ha' : aU HU π u ⊆ t := by
          by_contra ha'; exact hcr ⟨fun h1 => absurd h1 ho, fun h1 => absurd h1 ha'⟩
        exact ⟨⟨_, (hout _).2 ⟨ha', rfl⟩, fun c' hc' => ((hout c').1 hc').2⟩,
          fun a'' ha'' => ho ((hin a'').1 ha'').1⟩
  tgt := by
    intro z hz ha ht
    cases z with
    | lo t i => exact absurd ht id
    | up t i => exact absurd ht id
    | tgt r' i =>
      obtain ⟨w, hw, rfl, rfl, hin, hout⟩ := h.arcs_tgt E ha
      refine ⟨fun a a' h1 h2 => ((hin a).1 h1).2.trans ((hin a').1 h2).2.symm, ?_⟩
      by_cases hc : 1 < w.card
      · left
        have hL := hArc_left h.hU hlU hw hc
        have hR := hArc_right h.hU hlU hw hc
        refine ⟨Cpos leftT π ι κ (leftU w) (π w), Cpos leftT π ι κ (w \ leftU w) (π w),
          fun e => hlU.left_ne hw hc (h.Cpos_inj hR.1 hR.2.1 hL.1 hL.2.1
            (h.onRoute_child hR.1 hR.2.1 hR.2.2) (h.onRoute_child hL.1 hL.2.1 hL.2.2) e.symm),
          (hout _).2 ⟨_, hL.1, hL.2.1, hL.2.2, rfl⟩, (hout _).2 ⟨_, hR.1, hR.2.1, hR.2.2, rfl⟩,
          fun c' hc' => ?_, ⟨w, hw, hc, rfl, rfl⟩, ?_⟩
        · obtain ⟨c, hcH, hcne, hpc, rfl⟩ := (hout c').1 hc'
          rcases (hArc_child h.hU hlU ⟨hcH, hcne, hpc⟩).2.2.2 with e | e <;> rw [← hpc] at e ⊢
          · left; rw [hpc] at e ⊢; rw [e]
          · right; rw [hpc] at e ⊢; rw [e]
        · rintro ⟨w', hw', -, he, he'⟩
          simp only [Pos.tgt.injEq] at he
          have := h.ι_inj w hw w' hw' he.1 he.2
          subst this
          exact hlU.left_ne hw hc (h.Cpos_inj hR.1 hR.2.1 hL.1 hL.2.1
            (h.onRoute_child hR.1 hR.2.1 hR.2.2) (h.onRoute_child hL.1 hL.2.1 hL.2.2) he')
      · right
        refine ⟨(h.out0_iff E hw hlU).2 hc, ?_⟩
        have hwne : w ≠ univ := by
          intro e
          have := h.hU.card_pos hw
          rw [e, card_univ] at hc
          omega
        exact ⟨_, (hin _).2 ⟨hwne, rfl⟩⟩
  leaf1 := by
    intro hr1
    obtain ⟨x, rfl⟩ := card_eq_one.1 hr1
    have hxU := h.hU.singleton_mem x (mem_univ x)
    have hπx : π {x} = {x} := h.place.2 x
    refine ⟨.tgt {x} (ι {x}), rfl, ⟨⟨{x}, hxU, hπx, rfl⟩, trivial, ?_⟩, ?_⟩
    · have := (h.out0_iff E hxU hlU).2 (by rw [card_singleton]; omega)
      rwa [hπx] at this
    · intro z' hz' hl
      obtain ⟨ha, ht, h0⟩ := hl
      cases z' with
      | lo t i => exact absurd ht id
      | up t i => exact absurd ht id
      | tgt r' i =>
        obtain ⟨w, hw, hπw, rfl⟩ := ha
        have hr' : r' = {x} := hz'
        subst hr'
        rw [← hπw] at h0
        have hw1 := (h.out0_iff E hw hlU).1 h0
        obtain ⟨y, rfl⟩ := card_eq_one.1 (show w.card = 1 by have := h.hU.card_pos hw; omega)
        rw [h.place.2 y] at hπw
        rw [hπw]
  leaf2 := by
    intro hc z hz hl
    obtain ⟨ha, ht, h0⟩ := hl
    cases z with
    | lo t i => exact absurd ht id
    | up t i => exact absurd ht id
    | tgt r' i =>
      obtain ⟨w, hw, hπw, rfl⟩ := ha
      have hr' : r' = r := hz
      subst hr'
      rw [← hπw] at h0
      have hw1 := (h.out0_iff E hw hlU).1 h0
      obtain ⟨y, rfl⟩ := card_eq_one.1 (show w.card = 1 by have := h.hU.card_pos hw; omega)
      rw [← hπw, h.place.2 y, card_singleton] at hc
      omega

/-- **Claim 6.4 (`⇐`), the local conditions.** The constructed choices are consistent and
satisfy all local conditions. -/
theorem BuildHyp.valid (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    (buildCfg HT leftT HU π ι κ E).Valid HT p where
  loc_ok := fun r hr => h.locOK E hlU hn hr
  act_host := by
    intro z ha
    cases z with
    | tgt r i => obtain ⟨w, hw, rfl, -⟩ := ha; exact h.place.1 w hw
    | lo t i => exact ha.1
    | up t i => exact (h.hT.par_spec ha.1 ha.2.1).1
  loc_host := by
    rintro z z' ⟨u, hu, hne, r, hr, rfl, -⟩
    rw [h.host_Apos hu hne hr]; exact hr.1
  cons := by
    intro t i
    refine ⟨Iff.rfl, fun ha => ?_⟩
    obtain ⟨u, hu, hi, -, -, hd⟩ := h.arcs_lo E ha
    obtain ⟨u', hu', hi', -, -, hd'⟩ := h.arcs_up E (show (buildCfg HT leftT HU π ι κ E).act
      (.up t i) from ha)
    have := h.κ_inj t u u' hu hu' (hi.trans hi'.symm)
    subst this
    rw [hd, hd']
    have := (h.mem_cross.1 hu).2.2
    tauto

/-! ### Reachability along the routes -/

/-- The target position of a node of `U`. -/
def tgtB (π : Finset V → Finset V) (ι : Finset V → ℕ) (w : Finset V) : Pos V := .tgt (π w) (ι w)

omit [Nonempty V] in
lemma BuildHyp.tgtB_par {u : Finset V} :
    Apos leftT HU π ι κ u (aU HU π u) = tgtB π ι (IsHier.par HU u) := by
  unfold Apos tgtB aU; rw [ite_eq_left rfl]

lemma BuildHyp.Cpos_self {u : Finset V} : Cpos leftT π ι κ u (π u) = tgtB π ι u := by
  unfold Cpos tgtB; rw [ite_eq_left rfl]

lemma BuildHyp.harc_loc (_hlU : OrderedChildren HU leftU) (_hn : 1 < Fintype.card V)
    {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) (hr : OnRoute HT HU π u r) :
    (buildCfg HT leftT HU π ι κ E).harc (Apos leftT HU π ι κ u r) (Cpos leftT π ι κ u r) :=
  Or.inl (Or.inl ⟨u, hu, hne, r, hr, rfl, rfl⟩)

lemma BuildHyp.harc_up {t u : Finset V} (ht : t ∈ HT) (hu : u ∈ crossSet HU π t)
    (ha : aU HU π u ⊆ t) :
    (buildCfg HT leftT HU π ι κ E).harc (.lo t (κ t u)) (.up t (κ t u)) :=
  Or.inl (Or.inr ⟨trivial, rfl, ⟨ht, h.cross_ne_univ hu, u, hu, rfl⟩, ⟨u, hu, rfl, ha⟩⟩)

lemma BuildHyp.harc_down {t u : Finset V} (ht : t ∈ HT) (hu : u ∈ crossSet HU π t)
    (hc : π u ⊆ t) :
    (buildCfg HT leftT HU π ι κ E).harc (.up t (κ t u)) (.lo t (κ t u)) :=
  Or.inl (Or.inr ⟨trivial, rfl, ⟨ht, h.cross_ne_univ hu, u, hu, rfl⟩, ⟨u, hu, rfl, hc⟩⟩)

/-- Along a route, every exit position is reachable from the first one. -/
lemma BuildHyp.route_reach (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {u : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) :
    ∀ r, OnRoute HT HU π u r → ReflTransGen (buildCfg HT leftT HU π ι κ E).harc
      (Cpos leftT π ι κ u (aU HU π u)) (Cpos leftT π ι κ u r) := by
  obtain ⟨-, ha, hcH, hℓ, haℓ, hcℓ, hnb⟩ := h.route_basic hu hne
  set χ := buildCfg HT leftT HU π ι κ E
  -- the side of `a`
  have part1 : ∀ n, ∀ r, r.card = n → OnRoute HT HU π u r → aU HU π u ⊆ r →
      ReflTransGen χ.harc (Cpos leftT π ι κ u (aU HU π u)) (Cpos leftT π ι κ u r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro r hcard hr har
    by_cases hra : r = aU HU π u
    · rw [hra]
    · have hsr : aU HU π u ⊂ r := Finset.ssubset_iff_subset_ne.2 ⟨har, fun e => hra e.symm⟩
      obtain ⟨hdH, had, hdr, harc⟩ := toward_spec h.hT h.hl hr.1 ha hsr
      set d := toward leftT r (aU HU π u)
      have hAr : Apos leftT HU π ι κ u r = .up d (κ d u) := by
        unfold Apos; rw [ite_eq_right hra, ite_eq_left har]
      obtain ⟨-, -, hdc, -, -⟩ := h.Apos_up hu hne hr hAr
      have hrd : OnRoute HT HU π u d := ⟨hdH, Or.inl had, hdr.1.trans hr.2.2⟩
      have ih' := ih _ (hcard ▸ card_lt_card hdr) d rfl hrd had
      have hpos := (h.cross_pos hdH hdc).1 had
      rw [hpos.1] at ih'
      have e1 := h.harc_up E hdH hdc had
      rw [← hAr] at e1
      exact (ih'.tail e1).tail (h.harc_loc E hlU hn hu hne hr)
  -- the side of `c`
  have part2 : ∀ n, ∀ r, (lcaT HT (aU HU π u) (π u)).card - r.card = n →
      OnRoute HT HU π u r → ¬ aU HU π u ⊆ r →
      ReflTransGen χ.harc (Cpos leftT π ι κ u (aU HU π u)) (Cpos leftT π ι κ u r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro r hcard hr har
    have hcr : π u ⊆ r := hr.2.1.resolve_left har
    have hcross : u ∈ crossSet HU π r :=
      h.mem_cross.2 ⟨hu, hne, fun hh => har (hh.1 hcr)⟩
    obtain ⟨hru, -, hrℓ, hrp, -⟩ := h.cross_route hr.1 hcross
    have hpos := (h.cross_pos hr.1 hcross).2 hcr
    have hprev : ReflTransGen χ.harc (Cpos leftT π ι κ u (aU HU π u))
        (Cpos leftT π ι κ u (IsHier.par HT r)) := by
      by_cases hap : aU HU π u ⊆ IsHier.par HT r
      · exact part1 _ _ rfl hrp hap
      · have hlt : (lcaT HT (aU HU π u) (π u)).card - (IsHier.par HT r).card < n := by
          have h1 := card_lt_card (h.hT.ssubset_par hr.1 hru)
          have h2 := card_le_card hrp.2.2
          omega
        exact ih _ hlt _ rfl hrp hap
    rw [hpos.2] at hprev
    have e1 := h.harc_down E hr.1 hcross hcr
    rw [← hpos.1] at e1
    exact (hprev.tail e1).tail (h.harc_loc E hlU hn hu hne hr)
  intro r hr
  by_cases har : aU HU π u ⊆ r
  · exact part1 _ r rfl hr har
  · exact part2 _ r rfl hr har

lemma BuildHyp.reach_child (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {u : Finset V} (hu : u ∈ HU) (hne : u ≠ univ) :
    ReflTransGen (buildCfg HT leftT HU π ι κ E).harc (tgtB π ι (IsHier.par HU u)) (tgtB π ι u) := by
  have h1 := h.harc_loc E hlU hn hu hne (h.onRoute_a hu hne)
  rw [h.tgtB_par] at h1
  have h2 := h.route_reach E hlU hn hu hne (π u) (h.onRoute_c hu hne)
  rw [h.Cpos_self] at h2
  exact ReflTransGen.head h1 h2

lemma BuildHyp.reach_from_root (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    ∀ w ∈ HU, ReflTransGen (buildCfg HT leftT HU π ι κ E).harc (tgtB π ι univ) (tgtB π ι w) := by
  suffices key : ∀ n, ∀ w ∈ HU, (univ : Finset V).card - w.card = n →
      ReflTransGen (buildCfg HT leftT HU π ι κ E).harc (tgtB π ι univ) (tgtB π ι w) from
    fun w hw => key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn'
  by_cases hwu : w = univ
  · rw [hwu]
  · have hp := (h.hU.par_spec hw hwu).1
    have hlt : (univ : Finset V).card - (IsHier.par HU w).card < n := by
      have h1 := card_lt_card (h.hU.ssubset_par hw hwu)
      have h2 := card_le_card (subset_univ (IsHier.par HU w))
      omega
    exact (ih _ hlt _ hp rfl).trans (h.reach_child E hlU hn hw hwu)

/-! ### The root and connectivity -/

lemma BuildHyp.isRoot_iff (_hlU : OrderedChildren HU leftU) (_hn : 1 < Fintype.card V)
    {z : Pos V} : (buildCfg HT leftT HU π ι κ E).IsRoot z ↔ z = tgtB π ι univ := by
  constructor
  · rintro ⟨ha, ht, hno⟩
    cases z with
    | lo t i => exact absurd ht id
    | up t i => exact absurd ht id
    | tgt r i =>
      obtain ⟨w, hw, rfl, rfl, hin, -⟩ := h.arcs_tgt E ha
      by_contra hne
      have hwu : w ≠ univ := fun e => hne (by rw [e]; rfl)
      exact hno _ ((hin _).2 ⟨hwu, rfl⟩)
  · rintro rfl
    have ha : (buildCfg HT leftT HU π ι κ E).act (tgtB π ι univ) :=
      ⟨univ, h.hU.top_mem, rfl, rfl⟩
    refine ⟨ha, trivial, fun a ha' => ?_⟩
    obtain ⟨w, hw, hπw, hιw, hin, -⟩ := h.arcs_tgt E ha
    have := h.ι_inj w hw univ h.hU.top_mem hπw hιw
    subst this
    exact ((hin a).1 ha').1 rfl

lemma BuildHyp.good (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    (buildCfg HT leftT HU π ι κ E).Good HT p (tgtB π ι univ) := by
  have hv := h.valid E hlU hn
  set χ := buildCfg HT leftT HU π ι κ E
  have hreach : ∀ z, χ.act z →
      ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) (tgtB π ι univ) z := by
    have lift : ∀ a c, ReflTransGen χ.harc a c →
        ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) a c :=
      fun a c hac => ReflTransGen.mono (fun _ _ h' => Or.inl h') _ _ hac
    intro z hz
    cases z with
    | tgt r i =>
      obtain ⟨w, hw, rfl, rfl⟩ := hz
      exact lift _ _ (h.reach_from_root E hlU hn w hw)
    | lo t i =>
      obtain ⟨ht, -, u, hu, rfl⟩ := hz
      obtain ⟨huH, hne, hcr⟩ := h.mem_cross.1 hu
      obtain ⟨-, hrt, -, -, -⟩ := h.cross_route ht hu
      have hC := (h.reach_from_root E hlU hn _ (h.hU.par_spec huH hne).1).trans
        (ReflTransGen.head (h.tgtB_par (u := u) ▸ h.harc_loc E hlU hn huH hne
          (h.onRoute_a huH hne)) (h.route_reach E hlU hn huH hne t hrt))
      by_cases ha : aU HU π u ⊆ t
      · rw [((h.cross_pos ht hu).1 ha).1] at hC
        exact lift _ _ hC
      · have hc : π u ⊆ t := by
          by_contra hc; exact hcr ⟨fun h1 => absurd h1 hc, fun h1 => absurd h1 ha⟩
        have hloc := h.harc_loc E hlU hn huH hne hrt
        rw [((h.cross_pos ht hu).2 hc).1] at hloc
        exact (lift _ _ hC).tail (Or.inr hloc)
    | up t i =>
      obtain ⟨ht, -, u, hu, rfl⟩ := hz
      obtain ⟨huH, hne, hcr⟩ := h.mem_cross.1 hu
      obtain ⟨-, -, -, hrp, -⟩ := h.cross_route ht hu
      have hC := (h.reach_from_root E hlU hn _ (h.hU.par_spec huH hne).1).trans
        (ReflTransGen.head (h.tgtB_par (u := u) ▸ h.harc_loc E hlU hn huH hne
          (h.onRoute_a huH hne)) (h.route_reach E hlU hn huH hne _ hrp))
      by_cases hc : π u ⊆ t
      · rw [((h.cross_pos ht hu).2 hc).2] at hC
        exact lift _ _ hC
      · have ha : aU HU π u ⊆ t := by
          by_contra ha; exact hcr ⟨fun h1 => absurd h1 hc, fun h1 => absurd h1 ha⟩
        have hloc := h.harc_loc E hlU hn huH hne hrp
        rw [((h.cross_pos ht hu).1 ha).2] at hloc
        exact (lift _ _ hC).tail (Or.inr hloc)
  have hsymm : ∀ a c, ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) a c →
      ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) c a := by
    intro a c hac
    induction hac with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ReflTransGen.head (Or.symm hbc) ih
  refine ⟨hv, fun z z' hz hz' => (hsymm _ _ (hreach z hz)).trans (hreach z' hz'),
    (h.isRoot_iff E hlU hn).2 rfl, fun z hz => (h.isRoot_iff E hlU hn).1 hz⟩

/-! ### The represented layout is `U` -/

open Classical in
/-- The node of `U` whose route (or target) contains a position. -/
noncomputable def ownB (HU : Finset (Finset V)) (π : Finset V → Finset V) (ι : Finset V → ℕ)
    (κ : Finset V → Finset V → ℕ) : Pos V → Finset V
  | .tgt r i => uOf HU π ι (.tgt r i)
  | .lo t i => if h : ∃ u ∈ crossSet HU π t, κ t u = i then h.choose else univ
  | .up t i => if h : ∃ u ∈ crossSet HU π t, κ t u = i then h.choose else univ

omit [Nonempty V] in
lemma BuildHyp.uOf_tgtB {w : Finset V} (hw : w ∈ HU) : uOf HU π ι (tgtB π ι w) = w := by
  have hex : ∃ u ∈ HU, π u = π w ∧ ι u = ι w := ⟨w, hw, rfl, rfl⟩
  simp only [tgtB, uOf]
  rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact h.ι_inj _ h1 w hw h2 h3

omit [Nonempty V] in
lemma BuildHyp.ownB_tgtB {w : Finset V} (hw : w ∈ HU) : ownB HU π ι κ (tgtB π ι w) = w :=
  h.uOf_tgtB hw

omit [Nonempty V] in
lemma BuildHyp.ownB_lo {t u : Finset V} (hu : u ∈ crossSet HU π t) :
    ownB HU π ι κ (.lo t (κ t u)) = u := by
  have hex : ∃ u' ∈ crossSet HU π t, κ t u' = κ t u := ⟨u, hu, rfl⟩
  simp only [ownB]
  rw [dite_eq_left hex]
  exact h.κ_inj t _ u hex.choose_spec.1 hu hex.choose_spec.2

omit [Nonempty V] in
lemma BuildHyp.ownB_up {t u : Finset V} (hu : u ∈ crossSet HU π t) :
    ownB HU π ι κ (.up t (κ t u)) = u := by
  have hex : ∃ u' ∈ crossSet HU π t, κ t u' = κ t u := ⟨u, hu, rfl⟩
  simp only [ownB]
  rw [dite_eq_left hex]
  exact h.κ_inj t _ u hex.choose_spec.1 hu hex.choose_spec.2

omit [Nonempty V] in
lemma BuildHyp.ownB_Cpos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : ownB HU π ι κ (Cpos leftT π ι κ u r) = u := by
  rcases hz : Cpos leftT π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · obtain ⟨h1, rfl, rfl⟩ := h.Cpos_tgt hz
    rw [h1]; exact h.ownB_tgtB hu
  · obtain ⟨rfl, hc, -, rfl⟩ := h.Cpos_lo hu hne hr hz
    exact h.ownB_lo hc
  · obtain ⟨-, -, hc, -, rfl⟩ := h.Cpos_up hu hne hr hz
    exact h.ownB_up hc

omit [Nonempty V] in
lemma BuildHyp.ownB_Apos {u r : Finset V} (hu : u ∈ HU) (hne : u ≠ univ)
    (hr : OnRoute HT HU π u r) : u ⊆ ownB HU π ι κ (Apos leftT HU π ι κ u r) := by
  rcases hz : Apos leftT HU π ι κ u r with ⟨r', i⟩ | ⟨t, i⟩ | ⟨t, i⟩
  · obtain ⟨h1, rfl, rfl⟩ := h.Apos_tgt hz
    have hp := (h.hU.par_spec hu hne).1
    have : Pos.tgt r' (ι (IsHier.par HU u)) = tgtB π ι (IsHier.par HU u) := by
      rw [h1]; rfl
    rw [this, h.ownB_tgtB hp]
    exact (h.hU.ssubset_par hu hne).1
  · obtain ⟨rfl, hc, -, rfl⟩ := h.Apos_lo hu hne hr hz
    rw [h.ownB_lo hc]
  · obtain ⟨-, -, hc, -, rfl⟩ := h.Apos_up hu hne hr hz
    rw [h.ownB_up hc]

lemma BuildHyp.ownB_harc (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {z z' : Pos V} (hzz : (buildCfg HT leftT HU π ι κ E).harc z z') :
    ownB HU π ι κ z' ⊆ ownB HU π ι κ z := by
  rw [(h.valid E hlU hn).harc_iff_outN] at hzz
  rcases hzz with ⟨u, hu, hne, r, hr, rfl, rfl⟩ | ⟨hp, rfl, -, -⟩
  · rw [h.ownB_Cpos hu hne hr]; exact h.ownB_Apos hu hne hr
  · cases z with
    | tgt r i => exact absurd hp id
    | lo t i => exact subset_rfl
    | up t i => exact subset_rfl

lemma BuildHyp.ownB_reach (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {z z' : Pos V} (hzz : ReflTransGen (buildCfg HT leftT HU π ι κ E).harc z z') :
    ownB HU π ι κ z' ⊆ ownB HU π ι κ z := by
  induction hzz with
  | refl => exact subset_rfl
  | tail _ hbc ih => exact (h.ownB_harc E hlU hn hbc).trans ih

lemma BuildHyp.hat_eq (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) (x : V) :
    (buildCfg HT leftT HU π ι κ E).hat HT x = tgtB π ι {x} := by
  have hg := h.good E hlU hn
  obtain ⟨z, -, -, huniq⟩ := hg.leaf_at x (h.hT.singleton_mem x (mem_univ x))
  have hxU := h.hU.singleton_mem x (mem_univ x)
  have h1 := huniq _ (hg.hat_spec h.hT x).1 (hg.hat_spec h.hT x).2
  have hl : (buildCfg HT leftT HU π ι κ E).LeafPos (tgtB π ι {x}) := by
    refine ⟨⟨{x}, hxU, rfl, rfl⟩, trivial, ?_⟩
    exact (h.out0_iff E hxU hlU).2 (by rw [card_singleton]; omega)
  have h2 := huniq _ (show (tgtB π ι {x}).host HT = {x} from h.place.2 x) hl
  rw [h1, h2]

/-- **Claim 6.4 (`⇐`), representation.** The target of `w` lies above exactly the leaves of
`w`. -/
lemma BuildHyp.cl_tgtB (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {w : Finset V} (hw : w ∈ HU) : (buildCfg HT leftT HU π ι κ E).cl HT (tgtB π ι w) = w := by
  ext x
  rw [Config.mem_cl, h.hat_eq E hlU hn]
  constructor
  · intro hr
    have := h.ownB_reach E hlU hn hr
    rw [h.ownB_tgtB hw, h.ownB_tgtB (h.hU.singleton_mem x (mem_univ x))] at this
    exact this (mem_singleton_self x)
  · intro hx
    induction w using Finset.strongInduction with
    | H w ih =>
    by_cases hc : 1 < w.card
    · have hch : childOf leftU w x ∈ HU ∧ childOf leftU w x ⊂ w ∧ x ∈ childOf leftU w x ∧
          hArc HU w (childOf leftU w x) := by
        unfold childOf
        split_ifs with hxl
        · exact ⟨(hlU w hw hc).1, hlU.left_ssubset hw hc, hxl, hArc_left h.hU hlU hw hc⟩
        · exact ⟨(hlU w hw hc).2.1, hlU.right_ssubset hw hc, mem_sdiff.2 ⟨hx, hxl⟩,
            hArc_right h.hU hlU hw hc⟩
      obtain ⟨h1, h2, h3, h4⟩ := hch
      have := h.reach_child E hlU hn h1 h4.2.1
      rw [h4.2.2] at this
      exact this.trans (ih _ h2 h1 h3)
    · have : w = {x} := by
        have := h.hU.card_pos hw
        obtain ⟨y, rfl⟩ := card_eq_one.1 (show w.card = 1 by omega)
        rw [mem_singleton.1 hx]
      rw [this]

/-- The route of a child of `w` leaves `π w` towards the target of the child through ports. -/
lemma BuildHyp.child_ports (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {c : Finset V} (hc : c ∈ HU) (hcne : c ≠ univ) :
    ReflTransGen (buildCfg HT leftT HU π ι κ E).harc
      (Cpos leftT π ι κ c (π (IsHier.par HU c))) (tgtB π ι c) ∧
    (buildCfg HT leftT HU π ι κ E).PortsFrom
      (Cpos leftT π ι κ c (π (IsHier.par HU c))) (tgtB π ι c) := by
  have hreach := h.route_reach E hlU hn hc hcne (π c) (h.onRoute_c hc hcne)
  rw [h.Cpos_self] at hreach
  refine ⟨hreach, fun v hv hvz hne => ?_⟩
  have h1 := h.ownB_reach E hlU hn hv
  have h2 := h.ownB_reach E hlU hn hvz
  have e := h.ownB_Cpos hc hcne (h.onRoute_a hc hcne)
  unfold aU at e
  rw [e] at h1
  rw [h.ownB_tgtB hc] at h2
  have hown : ownB HU π ι κ v = c := subset_antisymm h1 h2
  rcases Pos.isPort_or_isTgt v with hp | ht
  · exact hp
  · exfalso
    have hg := h.good E hlU hn
    have hva := hg.anc_act' hvz ((h.good E hlU hn).valid.harc_act
      (show (buildCfg HT leftT HU π ι κ E).harc _ _ from
        (h.harc_loc E hlU hn hc hcne (h.onRoute_c hc hcne))) |>.2 |> fun hh => by
          rw [h.Cpos_self] at hh; exact hh)
    cases v with
    | lo t i => exact absurd ht id
    | up t i => exact absurd ht id
    | tgt r i =>
      obtain ⟨w', hw', rfl, rfl⟩ := hva
      have : ownB HU π ι κ (tgtB π ι w') = w' := h.ownB_tgtB hw'
      simp only [tgtB] at this
      rw [hown] at this
      exact hne (by rw [← this]; rfl)

/-! ### The encoding on the port graph -/

lemma BuildHyp.encH_φ_tgt {w c : Finset V} (hw : w ∈ HU) :
    (buildCfg HT leftT HU π ι κ E).encH.φ (tgtB π ι w) (Cpos leftT π ι κ c (π w)) =
      E.φ w (decide (Cpos leftT π ι κ c (π w) = Cpos leftT π ι κ (leftU w) (π w))) := by
  have hu := h.uOf_tgtB hw
  simp only [tgtB] at hu
  simp only [Config.encH, tgtB]
  rw [ite_eq_right (Pos.not_isPort_of_isTgt (show (Pos.tgt (π w) (ι w)).IsTgt from trivial))]
  simp only [buildCfg, hu]

lemma BuildHyp.labRel_child (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {c : Finset V} (hc : c ∈ HU) (hcne : c ≠ univ) (x : Pos V) (i : Fin b) :
    LabRel (buildCfg HT leftT HU π ι κ E).harc (buildCfg HT leftT HU π ι κ E).encH
      (Cpos leftT π ι κ c (π (IsHier.par HU c))) x i ↔
    LabRel (buildCfg HT leftT HU π ι κ E).harc (buildCfg HT leftT HU π ι κ E).encH
      (tgtB π ι c) x i := by
  obtain ⟨h1, h2⟩ := h.child_ports E hlU hn hc hcne
  exact (h.good E hlU hn).labRel_portsFrom h.hT h1 h2 x i

lemma BuildHyp.labRel_tgtB_mem (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    ∀ w ∈ HU, ∀ x ∈ w, LabRel (buildCfg HT leftT HU π ι κ E).harc
      (buildCfg HT leftT HU π ι κ E).encH (tgtB π ι w)
      ((buildCfg HT leftT HU π ι κ E).hat HT x) (E.lab w x) := by
  intro w hw
  induction w using Finset.strongInduction with
  | H w ih =>
  intro x hx
  have hg := h.good E hlU hn
  by_cases hc : 1 < w.card
  · have hch : childOf leftU w x ∈ HU ∧ childOf leftU w x ⊂ w ∧ x ∈ childOf leftU w x ∧
        hArc HU w (childOf leftU w x) := by
      unfold childOf
      split_ifs with hxl
      · exact ⟨(hlU w hw hc).1, hlU.left_ssubset hw hc, hxl, hArc_left h.hU hlU hw hc⟩
      · exact ⟨(hlU w hw hc).2.1, hlU.right_ssubset hw hc, mem_sdiff.2 ⟨hx, hxl⟩,
          hArc_right h.hU hlU hw hc⟩
    obtain ⟨h1, h2, h3, ⟨-, hcne, hpc⟩⟩ := hch
    set c := childOf leftU w x
    have hrec := ih c h2 h1 x h3
    rw [← h.labRel_child E hlU hn h1 hcne, hpc] at hrec
    have harc := h.harc_loc E hlU hn h1 hcne (h.onRoute_a h1 hcne)
    rw [h.tgtB_par, hpc] at harc
    have hac : aU HU π c = π w := by unfold aU; rw [hpc]
    rw [hac] at harc
    have := LabRel.step harc hrec
    rw [h.encH_φ_tgt E hw] at this
    rw [E.cons w hw hc x hx]
    convert this using 2
    have hL := hArc_left h.hU hlU hw hc
    have hdec : (Cpos leftT π ι κ c (π w) = Cpos leftT π ι κ (leftU w) (π w)) ↔ x ∈ leftU w := by
      constructor
      · intro e
        have := h.Cpos_inj h1 hcne hL.1 hL.2.1 (h.onRoute_child h1 hcne hpc)
          (h.onRoute_child hL.1 hL.2.1 hL.2.2) e
        rw [← this]; exact h3
      · intro hxl
        have : c = leftU w := by simp only [c, childOf, ite_eq_left hxl]
        rw [this]
    exact (decide_eq_decide.2 hdec).symm
  · have : w = {x} := by
      have := h.hU.card_pos hw
      obtain ⟨y, rfl⟩ := card_eq_one.1 (show w.card = 1 by omega)
      rw [mem_singleton.1 hx]
    subst this
    have hb := LabRel.base (E := (buildCfg HT leftT HU π ι κ E).encH) (hg.hat_leaf h.hT x)
    rw [h.hat_eq E hlU hn] at hb ⊢
    convert hb using 1
    show E.lab {x} x = E.lab (uOf HU π ι (tgtB π ι {x})) (pick (uOf HU π ι (tgtB π ι {x})))
    rw [h.uOf_tgtB (h.hU.singleton_mem x (mem_univ x)), pick_singleton]

lemma BuildHyp.labRel_tgtB_iff (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V)
    {w : Finset V} (hw : w ∈ HU) {x : V} {i : Fin b} :
    LabRel (buildCfg HT leftT HU π ι κ E).harc (buildCfg HT leftT HU π ι κ E).encH (tgtB π ι w)
      ((buildCfg HT leftT HU π ι κ E).hat HT x) i ↔ x ∈ w ∧ i = E.lab w x := by
  have hg := h.good E hlU hn
  constructor
  · intro hl
    have hx : x ∈ w := by
      rw [← h.cl_tgtB E hlU hn hw, Config.mem_cl]
      exact RTree.labRel_anc (R := hg.tree) hl
    exact ⟨hx, RTree.labRel_unique (R := hg.tree) hl (h.labRel_tgtB_mem E hlU hn w hw x hx)⟩
  · rintro ⟨hx, rfl⟩
    exact h.labRel_tgtB_mem E hlU hn w hw x hx

/-- **The encoding.** The encoding on the constructed port graph defines `G`. -/
theorem BuildHyp.definesG (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    (buildCfg HT leftT HU π ι κ E).DefinesG HT G := by
  have hg := h.good E hlU hn
  intro x y hxy e hv
  obtain ⟨u', cL, cR, i, j, h1, h2, h3, h4, h5, hlab⟩ := hv
  obtain ⟨w, hw, hc, rfl, rfl⟩ := h3
  have hta : (buildCfg HT leftT HU π ι κ E).act (.tgt (π w) (ι w)) := ⟨w, hw, rfl, rfl⟩
  have hL := hArc_left h.hU hlU hw hc
  have hR := hArc_right h.hU hlU hw hc
  obtain ⟨w', hw', hπ', hι', -, hout⟩ := h.arcs_tgt E hta
  have := h.ι_inj w hw w' hw' hπ'.symm hι'.symm
  subst this
  rw [hg.valid.harc_of_tgt (show (Pos.tgt (π w) (ι w)).IsTgt from trivial), hout] at h2
  obtain ⟨c, hcH, hcne, hpc, rfl⟩ := h2
  have hcR : c = w \ leftU w := by
    rcases (hArc_child h.hU hlU ⟨hcH, hcne, hpc⟩).2.2.2 with e' | e'
    · exfalso; apply h4; rw [e']; exact ⟨w, hw, hc, rfl, rfl⟩
    · exact e'
  subst hcR
  have hM : E.M w i j = e := by
    have : (buildCfg HT leftT HU π ι κ E).M (.tgt (π w) (ι w)) = E.M w := by
      show E.M (uOf HU π ι (tgtB π ι w)) = E.M w
      rw [h.uOf_tgtB hw]
    rw [← this]; exact h5
  have conv : ∀ c ∈ HU, c ≠ univ → IsHier.par HU c = w → ∀ z k,
      LabRel (buildCfg HT leftT HU π ι κ E).harc (buildCfg HT leftT HU π ι κ E).encH
        (Cpos leftT π ι κ c (π w)) ((buildCfg HT leftT HU π ι κ E).hat HT z) k →
      z ∈ c ∧ k = E.lab c z := by
    intro c hc' hcne' hpc' z k hk
    have := (h.labRel_child E hlU hn hc' hcne' _ k).1 (by rw [hpc']; exact hk)
    exact (h.labRel_tgtB_iff E hlU hn hc').1 this
  rcases hlab with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · obtain ⟨hxL, rfl⟩ := conv _ hL.1 hL.2.1 hL.2.2 x i k1
    obtain ⟨hyR, rfl⟩ := conv _ hR.1 hR.2.1 hR.2.2 y j k2
    rw [E.edges w hw hc x hxL y hyR, hM]
  · obtain ⟨hyL, rfl⟩ := conv _ hL.1 hL.2.1 hL.2.2 y i k1
    obtain ⟨hxR, rfl⟩ := conv _ hR.1 hR.2.1 hR.2.2 x j k2
    rw [G.adj_comm, E.edges w hw hc y hyL x hxR, hM]

/-- The represented layout is `U`. -/
lemma BuildHyp.clusters_eq (hlU : OrderedChildren HU leftU) (hn : 1 < Fintype.card V) :
    (buildCfg HT leftT HU π ι κ E).clusters HT p = HU := by
  have hg := h.good E hlU hn
  ext u
  rw [hg.mem_clusters h.hT]
  constructor
  · rintro ⟨z, hz, ht, rfl⟩
    cases z with
    | lo t i => exact absurd ht id
    | up t i => exact absurd ht id
    | tgt r i =>
      obtain ⟨w, hw, rfl, rfl⟩ := hz
      have := h.cl_tgtB E hlU hn hw
      simp only [tgtB] at this
      rw [this]; exact hw
  · intro hu
    exact ⟨tgtB π ι u, ⟨u, hu, rfl, rfl⟩, trivial, h.cl_tgtB E hlU hn hu⟩

end Build

/-- An injection of a finite set into the numbers below its size. -/
lemma exists_injOn_nat {α : Type*} (s : Finset α) :
    ∃ f : α → ℕ, (∀ a ∈ s, f a < s.card) ∧ Set.InjOn f s := by
  classical
  refine ⟨fun a => if ha : a ∈ s then (s.equivFin ⟨a, ha⟩).val else 0, fun a ha => ?_,
    fun a ha a' ha' he => ?_⟩
  · simp only [ha, dite_eq_left]; exact (s.equivFin ⟨a, ha⟩).isLt
  · simp only [mem_coe] at ha ha'
    simp only [ha, ha', dite_eq_left] at he
    have := s.equivFin.injective (Fin.ext he)
    exact congrArg Subtype.val this

/-- **Claim 6.4 (`⇐`).** If `λ_U(X) ≤ p` for every cluster `X` of `T`, then consistent local
choices on `T` represent `U`, give a connected `H` with exactly one root, and realize any class
encoding of `G` on `U` with `b` labels; in particular the encoding on `H` defines `G`. -/
theorem exists_config [Nonempty V] {HT : Finset (Finset V)} {leftT : Finset V → Finset V}
    (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) {G : SimpleGraph V}
    {leftU : Finset V → Finset V} {b p : ℕ} (U : Layout V) (hlU : OrderedChildren U.clusters leftU)
    (E : ClassEnc G U.clusters leftU b) (hn : 1 < Fintype.card V)
    (hsep : ∀ X ∈ HT, sepCost U X ≤ p) :
    ∃ χ : Config V b, ∃ ρ, ∃ hg : χ.Good HT p ρ, χ.DefinesG HT G ∧
      (hg.layout hT).clusters = U.clusters := by
  classical
  obtain ⟨π, hπ, hcong⟩ := (routing_iff ⟨HT, hT⟩ U p).1 hsep
  have hfib := fiber_le ⟨HT, hT⟩ U hπ hcong
  choose F hF using fun t => exists_injOn_nat (U.clusters.filter fun u => π u = t)
  choose K hK using fun t => exists_injOn_nat (crossSet U.clusters π t)
  have hB : BuildHyp HT leftT U.clusters π (fun u => F (π u) u) K p := by
    refine ⟨hT, hl, U.isHier, hπ, fun u hu => ?_, fun u hu u' hu' he hi => ?_,
      fun t ht u hu => ?_, fun t u u' hu hu' he => ?_⟩
    · have h1 := (hF (π u)).1 u (mem_filter.2 ⟨hu, rfl⟩)
      have h2 := hfib (π u) (hπ.1 u hu)
      omega
    · rw [← he] at hi
      exact (hF (π u)).2 (mem_filter.2 ⟨hu, rfl⟩) (mem_filter.2 ⟨hu', he.symm⟩) hi
    · have htu : t ≠ univ := by
        rintro rfl
        simp [crossSet] at hu
      have h1 := (hK t).1 u hu
      have h2 := hcong t ht htu
      unfold congestion at h2
      unfold crossSet at h1
      omega
    · exact (hK t).2 hu hu' he
  have hg := hB.good E hlU hn
  exact ⟨_, _, hg, hB.definesG E hlU hn, hB.clusters_eq E hlU hn⟩

end CwApprox
