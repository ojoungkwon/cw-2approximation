import CwApprox.Normal

/-!
# Lemma 6.1: placements of a target layout on the input layout

Nodes of a layout are its clusters and an edge is given by its lower cluster `u` (the other end
is `par u`).  For a set `S` of nodes of `U`, `cutSet S` is the set of edges of `U` with exactly
one end in `S`, and `leafSet S` is the set of vertices whose leaf lies in `S`.

A placement `π` of `U` on `T` maps the nodes of `U` to nodes of `T` and fixes the leaves.  The
route of an edge of `U` passes through the edge of `T` above `t` exactly when one end of the edge
is placed in the subtree of `t` (at a cluster `⊆ t`) and the other is not; the congestion of `t`
counts these edges of `U`.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cut

variable (H : Finset (Finset V))

/-- The edges (lower clusters) of the tree `H` with exactly one end in `S`. -/
def cutSet (S : Finset (Finset V)) : Finset (Finset V) :=
  (H.erase univ).filter fun u => ¬ (u ∈ S ↔ IsHier.par H u ∈ S)

/-- `δ(S)`. -/
def cutCard (S : Finset (Finset V)) : ℕ := (cutSet H S).card

/-- The vertices whose leaves lie in `S`. -/
def leafSet (S : Finset (Finset V)) : Finset V := univ.filter fun v => {v} ∈ S

variable {H}

lemma leafSet_inter (S S' : Finset (Finset V)) : leafSet (S ∩ S') = leafSet S ∩ leafSet S' := by
  ext v; simp [leafSet]

lemma leafSet_union (S S' : Finset (Finset V)) : leafSet (S ∪ S') = leafSet S ∪ leafSet S' := by
  ext v; simp [leafSet]

lemma leafSet_sdiff (S S' : Finset (Finset V)) : leafSet (S \ S') = leafSet S \ leafSet S' := by
  ext v; simp [leafSet]

lemma cutCard_eq_sum (S : Finset (Finset V)) :
    cutCard H S = ∑ u ∈ H.erase univ, if ¬ (u ∈ S ↔ IsHier.par H u ∈ S) then 1 else 0 := by
  unfold cutCard cutSet
  rw [card_filter]

/-- `δ` is submodular. -/
lemma cut_submod (S S' : Finset (Finset V)) :
    cutCard H (S ∩ S') + cutCard H (S ∪ S') ≤ cutCard H S + cutCard H S' := by
  simp only [cutCard_eq_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases a : u ∈ S <;> by_cases a' : u ∈ S' <;> by_cases b : IsHier.par H u ∈ S <;>
    by_cases b' : IsHier.par H u ∈ S' <;> simp [a, a', b, b']

/-- `δ` is posimodular. -/
lemma cut_posimod (S S' : Finset (Finset V)) :
    cutCard H (S \ S') + cutCard H (S' \ S) ≤ cutCard H S + cutCard H S' := by
  simp only [cutCard_eq_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases a : u ∈ S <;> by_cases a' : u ∈ S' <;> by_cases b : IsHier.par H u ∈ S <;>
    by_cases b' : IsHier.par H u ∈ S' <;> simp [a, a', b, b']

end Cut

/-! ### Minimizers -/

section Minimizers

variable {H : Finset (Finset V)} (hH : IsHier univ H)

/-- The node sets of `H` whose leaves are `X`. -/
def cand (H : Finset (Finset V)) (X : Finset V) : Finset (Finset (Finset V)) :=
  H.powerset.filter fun S => leafSet S = X


lemma mem_cand {X : Finset V} {S : Finset (Finset V)} :
    S ∈ cand H X ↔ S ⊆ H ∧ leafSet S = X := by
  rw [cand, mem_filter, mem_powerset]

include hH

lemma cand_nonempty (X : Finset V) : (cand H X).Nonempty := by
  refine ⟨H.filter (· ⊆ X), mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩⟩
  ext v
  simp only [leafSet, mem_filter, mem_univ, true_and, singleton_subset_iff]
  exact ⟨fun h => h.2, fun h => ⟨hH.singleton_mem v (mem_univ v), h⟩⟩

/-- `λ'(X) = min δ(S)` over the node sets with leaves `X`. -/
def lam (X : Finset V) : ℕ := (cand H X).inf' (cand_nonempty hH X) (cutCard H)

lemma lam_le {X : Finset V} {S : Finset (Finset V)} (hS : S ∈ cand H X) :
    lam hH X ≤ cutCard H S := inf'_le _ hS

/-- The minimizers. -/
def mins (X : Finset V) : Finset (Finset (Finset V)) :=
  (cand H X).filter fun S => cutCard H S = lam hH X

lemma mins_nonempty (X : Finset V) : (mins hH X).Nonempty := by
  obtain ⟨S, hS, he⟩ := exists_mem_eq_inf' (cand_nonempty hH X) (cutCard H)
  exact ⟨S, mem_filter.2 ⟨hS, he.symm⟩⟩

lemma mins_inter {X : Finset V} {S S' : Finset (Finset V)} (hS : S ∈ mins hH X)
    (hS' : S' ∈ mins hH X) : S ∩ S' ∈ mins hH X := by
  rw [mins, mem_filter, mem_cand] at hS hS' ⊢
  have h1 : S ∩ S' ∈ cand H X := mem_cand.2 ⟨inter_subset_left.trans hS.1.1,
    by rw [leafSet_inter, hS.1.2, hS'.1.2, inter_self]⟩
  have h2 : S ∪ S' ∈ cand H X := mem_cand.2 ⟨union_subset hS.1.1 hS'.1.1,
    by rw [leafSet_union, hS.1.2, hS'.1.2, union_self]⟩
  have := cut_submod (H := H) S S'
  have l1 := lam_le hH h1
  have l2 := lam_le hH h2
  exact ⟨mem_cand.1 h1, by omega⟩

/-- The inclusion-minimal minimizer `S_X`. -/
def SX (X : Finset V) : Finset (Finset V) := (mins hH X).inf' (mins_nonempty hH X) id

lemma SX_mem (X : Finset V) : SX hH X ∈ mins hH X :=
  inf'_induction (mins_nonempty hH X) id (p := fun S => S ∈ mins hH X)
    (fun _ h₁ _ h₂ => mins_inter hH h₁ h₂) (fun _ h => h)

lemma SX_sub {X : Finset V} : SX hH X ⊆ H :=
  (mem_cand.1 (mem_filter.1 (SX_mem hH X)).1).1

lemma SX_leaf (X : Finset V) : leafSet (SX hH X) = X :=
  (mem_cand.1 (mem_filter.1 (SX_mem hH X)).1).2

lemma SX_cut (X : Finset V) : cutCard H (SX hH X) = lam hH X :=
  (mem_filter.1 (SX_mem hH X)).2

lemma SX_le {X : Finset V} {S : Finset (Finset V)} (hS : S ∈ mins hH X) : SX hH X ⊆ S :=
  inf'_le id hS

lemma SX_mono {X Y : Finset V} (hXY : X ⊆ Y) : SX hH X ⊆ SX hH Y := by
  have h1 : SX hH X ∩ SX hH Y ∈ cand H X := mem_cand.2 ⟨inter_subset_left.trans (SX_sub hH),
    by rw [leafSet_inter, SX_leaf, SX_leaf, inter_eq_left.2 hXY]⟩
  have h2 : SX hH X ∪ SX hH Y ∈ cand H Y := mem_cand.2 ⟨union_subset (SX_sub hH) (SX_sub hH),
    by rw [leafSet_union, SX_leaf, SX_leaf, union_eq_right.2 hXY]⟩
  have := cut_submod (H := H) (SX hH X) (SX hH Y)
  have l1 := lam_le hH h1
  have l2 := lam_le hH h2
  rw [SX_cut, SX_cut] at this
  have hmin : SX hH X ∩ SX hH Y ∈ mins hH X := mem_filter.2 ⟨h1, by omega⟩
  exact (SX_le hH hmin).trans inter_subset_right

lemma SX_disj {X Y : Finset V} (hXY : Disjoint X Y) : Disjoint (SX hH X) (SX hH Y) := by
  have h1 : SX hH X \ SX hH Y ∈ cand H X := mem_cand.2 ⟨sdiff_subset.trans (SX_sub hH),
    by rw [leafSet_sdiff, SX_leaf, SX_leaf, sdiff_eq_self_of_disjoint hXY]⟩
  have h2 : SX hH Y \ SX hH X ∈ cand H Y := mem_cand.2 ⟨sdiff_subset.trans (SX_sub hH),
    by rw [leafSet_sdiff, SX_leaf, SX_leaf, sdiff_eq_self_of_disjoint hXY.symm]⟩
  have := cut_posimod (H := H) (SX hH X) (SX hH Y)
  have l1 := lam_le hH h1
  have l2 := lam_le hH h2
  rw [SX_cut, SX_cut] at this
  have hmin : SX hH X \ SX hH Y ∈ mins hH X := mem_filter.2 ⟨h1, by omega⟩
  have := SX_le hH hmin
  rw [disjoint_iff_inter_eq_empty]
  ext u
  simp only [mem_inter, notMem_empty, iff_false, not_and]
  intro hu hu'
  exact (mem_sdiff.1 (this hu)).2 hu'

/-- Along the chain of clusters containing a vertex, a node set without cut edges is constant. -/
lemma chain_const {S : Finset (Finset V)} (hcut : cutSet H S = ∅) {v : V} :
    ∀ n, ∀ c ∈ H, c.card = n → v ∈ c → ({v} ∈ S ↔ c ∈ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn hv
  by_cases h1 : c.card = 1
  · obtain ⟨w, rfl⟩ := card_eq_one.1 h1
    rw [mem_singleton] at hv
    subst hv
    exact Iff.rfl
  · have hc1 : 1 < c.card := by have := hH.card_pos hc; omega
    obtain ⟨c₁, h1', c₂, h2', hd, hu⟩ := hH.binary c hc hc1
    have hcard1 : c₁.card < n := hn ▸ card_lt_card (hu ▸ hH.ssubset_of_child_left h2' hd)
    have hcard2 : c₂.card < n := hn ▸ card_lt_card (hu ▸ hH.ssubset_of_child_right h1' hd)
    have hstep : ∀ c' ∈ H, c' ⊂ c → IsHier.par H c' = c → (c' ∈ S ↔ c ∈ S) := by
      intro c' hc' hc'c hpar
      have hne : c' ≠ univ := fun e => hc'c.2 (e ▸ subset_univ c)
      have : c' ∉ cutSet H S := by rw [hcut]; exact notMem_empty _
      rw [cutSet, mem_filter, not_and, not_not] at this
      rw [← hpar]
      exact this (mem_erase.2 ⟨hne, hc'⟩)
    rw [← hu] at hv
    rcases mem_union.1 hv with hv1 | hv2
    · rw [ih _ hcard1 c₁ h1' rfl hv1]
      exact hstep c₁ h1' (hu ▸ hH.ssubset_of_child_left h2' hd) (hH.par_child hc h1' h2' hd hu)
    · rw [ih _ hcard2 c₂ h2' rfl hv2]
      exact hstep c₂ h2' (hu ▸ hH.ssubset_of_child_right h1' hd)
        (hH.par_child_right hc h1' h2' hd hu)

lemma SX_univ : SX hH univ = H := by
  apply subset_antisymm (SX_sub hH)
  have hcutH : cutSet H H = ∅ := by
    rw [cutSet, filter_eq_empty_iff]
    intro u hu
    obtain ⟨hne, huH⟩ := mem_erase.1 hu
    simp only [not_not]
    exact ⟨fun _ => (hH.par_spec huH hne).1, fun _ => huH⟩
  have hlam : lam hH univ = 0 := by
    apply Nat.eq_zero_of_le_zero
    have := lam_le hH (X := univ) (S := H) (mem_cand.2 ⟨subset_rfl, by
      ext v; simp [leafSet, hH.singleton_mem v (mem_univ v)]⟩)
    rwa [cutCard, hcutH, card_empty] at this
  have hcut : cutSet H (SX hH univ) = ∅ := by
    have := SX_cut hH univ
    rw [hlam, cutCard, card_eq_zero] at this
    exact this
  intro c hc
  obtain ⟨v, hv⟩ := hH.nonempty c hc
  have hvS : {v} ∈ SX hH univ := by
    have : v ∈ leafSet (SX hH univ) := by rw [SX_leaf]; exact mem_univ v
    simpa [leafSet] using this
  exact (chain_const hH hcut _ c hc rfl hv).1 hvS

end Minimizers

/-! ### `λ'` is the separation cost -/

section Lam

variable {H : Finset (Finset V)} (hH : IsHier univ H)
include hH

/-- The smallest cluster containing two vertices. -/
lemma exists_lca' (x y : V) :
    ∃ L ∈ H, x ∈ L ∧ y ∈ L ∧ ∀ c ∈ H, x ∈ c → y ∈ c → L ⊆ c := by
  have hne : (H.filter fun c => x ∈ c ∧ y ∈ c).Nonempty :=
    ⟨univ, mem_filter.2 ⟨hH.top_mem, mem_univ _, mem_univ _⟩⟩
  obtain ⟨L, hL, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter] at hL
  refine ⟨L, hL.1, hL.2.1, hL.2.2, fun c hc hxc hyc => ?_⟩
  rcases hH.laminar L hL.1 c hc with h | h | h
  · exact h
  · have := hmin c (mem_filter.2 ⟨hc, hxc, hyc⟩)
    rw [Finset.eq_of_subset_of_card_le h this]
  · exact absurd (mem_inter.2 ⟨hL.2.1, hxc⟩) (by rw [disjoint_iff_inter_eq_empty.1 h]; simp)

/-- The edges cut by a node set with leaves `X` separate `X`. -/
lemma separates_cut (U : Layout V) (hU : U.clusters = H) {X : Finset V}
    {S : Finset (Finset V)} (hS : leafSet S = X) : Separates U X (cutSet H S) := by
  refine ⟨by rw [hU]; exact filter_subset _ _, fun x hx y hy => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨L, hL, hxL, hyL, hLmin⟩ := exists_lca' hH x y
  -- along the chain from a leaf to the lca, the status is constant
  have hchain : ∀ a b : V, a ∈ L → b ∈ L → (∀ c ∈ H, a ∈ c → b ∈ c → L ⊆ c) →
      (∀ c ∈ cutSet H S, ¬ ((a ∈ c ∧ b ∉ c) ∨ (a ∉ c ∧ b ∈ c))) →
      ∀ n, ∀ u ∈ H, Fintype.card V - u.card = n → a ∈ u → b ∉ u → (u ∈ S ↔ L ∈ S) := by
    intro a b haL hbL hmin hnc n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u hu hn hau hbu
    have hune : u ≠ univ := fun e => hbu (e ▸ mem_univ b)
    obtain ⟨hpH, -, -, -⟩ := hH.par_spec hu hune
    have hup : u ⊂ IsHier.par H u := hH.ssubset_par hu hune
    have hstat : u ∈ S ↔ IsHier.par H u ∈ S := by
      by_contra hc
      exact hnc u (mem_filter.2 ⟨mem_erase.2 ⟨hune, hu⟩, hc⟩) (Or.inl ⟨hau, hbu⟩)
    rw [hstat]
    by_cases hbp : b ∈ IsHier.par H u
    · have huL : u ⊂ L := by
        rcases hH.laminar u hu L hL with h | h | h
        · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hbu (e ▸ hbL)⟩
        · exact absurd (h hbL) hbu
        · exact absurd (mem_inter.2 ⟨hau, haL⟩) (by rw [disjoint_iff_inter_eq_empty.1 h]; simp)
      have : IsHier.par H u = L := le_antisymm (par_le hH hL huL)
        (hmin _ hpH (hup.1 hau) hbp)
      rw [this]
    · have hcard : u.card < (IsHier.par H u).card := card_lt_card hup
      have hle : (IsHier.par H u).card ≤ Fintype.card V := card_le_univ _
      exact ih _ (by omega) _ hpH rfl (hup.1 hau) hbp
  have hnc : ∀ c ∈ cutSet H S, ¬ ((x ∈ c ∧ y ∉ c) ∨ (x ∉ c ∧ y ∈ c)) := by
    intro c hc h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hno c hc).1 h1)
    · exact (hno c hc).2 h1 h2
  have hnc' : ∀ c ∈ cutSet H S, ¬ ((y ∈ c ∧ x ∉ c) ∨ (y ∉ c ∧ x ∈ c)) := by
    intro c hc h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnc c hc (Or.inr ⟨h2, h1⟩)
    · exact hnc c hc (Or.inl ⟨h2, h1⟩)
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have h1 := hchain x y hxL hyL hLmin hnc _ {x} (hH.singleton_mem x (mem_univ x)) rfl
    (mem_singleton_self x) (fun h => hxy (mem_singleton.1 h).symm)
  have h2 := hchain y x hyL hxL (fun c hc h1 h2 => hLmin c hc h2 h1) hnc' _ {y}
    (hH.singleton_mem y (mem_univ y)) rfl (mem_singleton_self y)
    (fun h => hxy (mem_singleton.1 h))
  have hxS : {x} ∈ S := by
    have : x ∈ leafSet S := by rw [hS]; exact hx
    simpa [leafSet] using this
  have hyS : {y} ∉ S := by
    intro h
    have : y ∈ leafSet S := by simpa [leafSet] using h
    rw [hS] at this
    exact hy this
  exact hyS (h2.2 (h1.1 hxS))

lemma sepCost_le_cut (U : Layout V) (hU : U.clusters = H) {X : Finset V}
    {S : Finset (Finset V)} (hS : leafSet S = X) : sepCost U X ≤ cutCard H S :=
  Nat.sInf_le ⟨_, separates_cut hH U hU hS, rfl⟩

/-- `λ'(X) ≤ λ_U(X)`: a separating edge set gives a node set with the same boundary. -/
lemma lam_le_sepCost (U : Layout V) (hU : U.clusters = H) (X : Finset V) :
    lam hH X ≤ sepCost U X := by
  -- a separating set of minimum size
  have hne : {n | ∃ D, Separates U X D ∧ D.card = n}.Nonempty := by
    refine ⟨_, H.erase univ, ⟨by rw [hU], fun x hx y hy => ?_⟩, rfl⟩
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    refine ⟨{x}, mem_erase.2 ⟨fun e => ?_, hH.singleton_mem x (mem_univ x)⟩,
      Or.inl ⟨mem_singleton_self x, fun h => hxy (mem_singleton.1 h).symm⟩⟩
    have : y ∈ ({x} : Finset V) := e ▸ mem_univ y
    exact hxy (mem_singleton.1 this).symm
  obtain ⟨D, ⟨hDsub, hDsep⟩, hDcard⟩ := Nat.sInf_mem hne
  rw [hU] at hDsub
  -- the nodes joined to a leaf of `X` without crossing `D`
  set S : Finset (Finset V) :=
    H.filter fun u => ∃ x ∈ X, ∀ c ∈ D, (u ⊆ c ↔ x ∈ c) with hSdef
  have hleaf : leafSet S = X := by
    ext v
    simp only [leafSet, hSdef, mem_filter, mem_univ, true_and, singleton_subset_iff]
    constructor
    · rintro ⟨-, x, hx, hall⟩
      by_contra hv
      obtain ⟨c, hc, hc'⟩ := hDsep x hx v hv
      have := hall c hc
      tauto
    · intro hv
      exact ⟨hH.singleton_mem v (mem_univ v), v, hv, fun c _ => Iff.rfl⟩
  have hcut : cutSet H S ⊆ D := by
    intro u hu
    rw [cutSet, mem_filter, mem_erase] at hu
    obtain ⟨⟨hune, huH⟩, hcu⟩ := hu
    by_contra huD
    apply hcu
    obtain ⟨hpH, -, -, -⟩ := hH.par_spec huH hune
    have hup := hH.ssubset_par huH hune
    -- `u` and its parent lie in the same members of `D`
    have hsame : ∀ c ∈ D, (u ⊆ c ↔ IsHier.par H u ⊆ c) := by
      intro c hc
      have hcH : c ∈ H := (mem_erase.1 (hDsub hc)).2
      constructor
      · intro huc
        have hne : u ≠ c := fun e => huD (e ▸ hc)
        exact par_le hH hcH (Finset.ssubset_iff_subset_ne.2 ⟨huc, hne⟩)
      · intro hpc
        exact hup.1.trans hpc
    simp only [hSdef, mem_filter]
    constructor
    · rintro ⟨-, x, hx, hall⟩
      exact ⟨hpH, x, hx, fun c hc => (hsame c hc).symm.trans (hall c hc)⟩
    · rintro ⟨-, x, hx, hall⟩
      exact ⟨huH, x, hx, fun c hc => (hsame c hc).trans (hall c hc)⟩
  have hSc : S ∈ cand H X := mem_cand.2 ⟨filter_subset _ _, hleaf⟩
  calc lam hH X ≤ cutCard H S := lam_le hH hSc
    _ ≤ D.card := card_le_card hcut
    _ = sepCost U X := hDcard

end Lam

/-! ### Placements and congestion -/

/-- A placement of the layout with clusters `HU` on the layout with clusters `HT`. -/
def IsPlacement (HT HU : Finset (Finset V)) (π : Finset V → Finset V) : Prop :=
  (∀ u ∈ HU, π u ∈ HT) ∧ ∀ x : V, π {x} = {x}

/-- The congestion of the edge of `T` above its cluster `t`: the number of edges of `U` with
exactly one end placed in the subtree of `t`. -/
def congestion (HU : Finset (Finset V)) (π : Finset V → Finset V) (t : Finset V) : ℕ :=
  ((HU.erase univ).filter fun u => ¬ (π u ⊆ t ↔ π (IsHier.par HU u) ⊆ t)).card

lemma congestion_eq {HU : Finset (Finset V)} (hH : IsHier univ HU) (π : Finset V → Finset V)
    (t : Finset V) : congestion HU π t = cutCard HU (HU.filter fun u => π u ⊆ t) := by
  unfold congestion cutCard cutSet
  congr 1
  apply filter_congr
  intro u hu
  obtain ⟨hne, huH⟩ := mem_erase.1 hu
  have hpH := (hH.par_spec huH hne).1
  simp [huH, hpH]

/-- **Lemma 6.1, (ii) ⇒ (i).** -/
theorem sepCost_le_of_placement (T U : Layout V) {p : ℕ} {π : Finset V → Finset V}
    (hπ : IsPlacement T.clusters U.clusters π)
    (hc : ∀ t ∈ T.clusters, t ≠ univ → congestion U.clusters π t ≤ p) :
    ∀ X ∈ T.clusters, sepCost U X ≤ p := by
  intro X hX
  by_cases hXu : X = univ
  · subst hXu; rw [sepCost_univ]; exact Nat.zero_le _
  · have hleaf : leafSet (U.clusters.filter fun u => π u ⊆ X) = X := by
      ext v
      simp [leafSet, hπ.2, U.isHier.singleton_mem v (mem_univ v)]
    calc sepCost U X ≤ cutCard U.clusters (U.clusters.filter fun u => π u ⊆ X) :=
          sepCost_le_cut U.isHier U rfl hleaf
      _ = congestion U.clusters π X := (congestion_eq U.isHier π X).symm
      _ ≤ p := hc X hX hXu

/-- **Lemma 6.1, (i) ⇒ (ii).** Placing every node `u` of `U` at the deepest cluster `t` of `T`
whose minimal minimizer `S_t` contains `u` gives congestion `λ_U(t)` on the edge above `t`. -/
theorem exists_placement (T U : Layout V) {p : ℕ}
    (h : ∀ X ∈ T.clusters, sepCost U X ≤ p) :
    ∃ π, IsPlacement T.clusters U.clusters π ∧
      ∀ t ∈ T.clusters, t ≠ univ → congestion U.clusters π t ≤ p := by
  have hT := T.isHier
  have hU := U.isHier
  have hex : ∀ u, ∃ t, u ∈ U.clusters → t ∈ T.clusters ∧ u ∈ SX hU t ∧
      ∀ t' ∈ T.clusters, u ∈ SX hU t' → t ⊆ t' := by
    intro u
    by_cases hu : u ∈ U.clusters
    · have hne : (T.clusters.filter fun t => u ∈ SX hU t).Nonempty :=
        ⟨univ, mem_filter.2 ⟨hT.top_mem, by rw [SX_univ]; exact hu⟩⟩
      obtain ⟨t, ht, hmin⟩ := exists_min_image _ Finset.card hne
      rw [mem_filter] at ht
      refine ⟨t, fun _ => ⟨ht.1, ht.2, fun t' ht' hut' => ?_⟩⟩
      rcases hT.laminar t ht.1 t' ht' with h | h | h
      · exact h
      · have := hmin t' (mem_filter.2 ⟨ht', hut'⟩)
        rw [Finset.eq_of_subset_of_card_le h this]
      · exact absurd (mem_inter.2 ⟨ht.2, hut'⟩)
          (by rw [disjoint_iff_inter_eq_empty.1 (SX_disj hU h)]; simp)
    · exact ⟨univ, fun h => absurd h hu⟩
  choose π hπ using hex
  have hleafπ : ∀ x : V, π {x} = {x} := by
    intro x
    obtain ⟨-, hin, hmin⟩ := hπ {x} (hU.singleton_mem x (mem_univ x))
    have h1 : π {x} ⊆ {x} := hmin {x} (hT.singleton_mem x (mem_univ x)) (by
      have : x ∈ leafSet (SX hU {x}) := by rw [SX_leaf]; exact mem_singleton_self x
      simpa [leafSet] using this)
    have h2 : x ∈ π {x} := by
      have : x ∈ leafSet (SX hU (π {x})) := by simpa [leafSet] using hin
      rwa [SX_leaf] at this
    exact subset_antisymm h1 (singleton_subset_iff.2 h2)
  refine ⟨π, ⟨fun u hu => (hπ u hu).1, hleafπ⟩, fun t ht _ => ?_⟩
  have hZ : (U.clusters.filter fun u => π u ⊆ t) = SX hU t := by
    ext u
    rw [mem_filter]
    constructor
    · rintro ⟨hu, hut⟩
      obtain ⟨-, hin, -⟩ := hπ u hu
      exact SX_mono hU hut hin
    · intro hu
      have huH := SX_sub hU hu
      exact ⟨huH, (hπ u huH).2.2 t ht hu⟩
  rw [congestion_eq hU, hZ, SX_cut]
  exact (lam_le_sepCost hU U rfl t).trans (h t ht)

/-! ### The size of a fiber -/

section Fiber

variable {H : Finset (Finset V)} (hH : IsHier univ H)
include hH

/-- Removing a lowest node `z` of `Z`. -/
lemma cut_remove_lowest {Z : Finset (Finset V)} {z : Finset V} (hz : z ∈ Z)
    (hzH : z ∈ H) (hlow : ∀ c ∈ Z, ¬ c ⊂ z) :
    ((cutSet H (Z.erase z)).erase z).card + (if 1 < z.card then 2 else 0) ≤ cutCard H Z := by
  have hA : (cutSet H (Z.erase z)).erase z ⊆ cutSet H Z := by
    intro u hu
    obtain ⟨huz, hu⟩ := mem_erase.1 hu
    rw [cutSet, mem_filter] at hu ⊢
    obtain ⟨hue, hcut⟩ := hu
    obtain ⟨hune, huH⟩ := mem_erase.1 hue
    have hpz : IsHier.par H u ≠ z := by
      intro hp
      have huz' : u ⊂ z := hp ▸ hH.ssubset_par huH hune
      have hnu : u ∉ Z := fun h => hlow u h huz'
      apply hcut
      rw [hp]
      simp [hnu]
    refine ⟨hue, fun hiff => hcut ?_⟩
    rw [mem_erase, mem_erase]
    simp only [huz, hpz, ne_eq, not_false_eq_true, true_and]
    exact hiff
  by_cases hint : 1 < z.card
  · rw [ite_eq_left hint]
    obtain ⟨c₁, h1, c₂, h2, hd, hu⟩ := hH.binary z hzH hint
    have hc1 : c₁ ⊂ z := hu ▸ hH.ssubset_of_child_left h2 hd
    have hc2 : c₂ ⊂ z := hu ▸ hH.ssubset_of_child_right h1 hd
    have hp1 := hH.par_child hzH h1 h2 hd hu
    have hp2 := hH.par_child_right hzH h1 h2 hd hu
    have hne1 : c₁ ≠ univ := fun e => hc1.2 (e ▸ subset_univ z)
    have hne2 : c₂ ≠ univ := fun e => hc2.2 (e ▸ subset_univ z)
    have hcut : ∀ c ∈ H, c ≠ univ → c ⊂ z → IsHier.par H c = z →
        c ∈ cutSet H Z ∧ c ∉ (cutSet H (Z.erase z)).erase z := by
      intro c hcH hcu hcz hpc
      have hcZ : c ∉ Z := fun h => hlow c h hcz
      refine ⟨mem_filter.2 ⟨mem_erase.2 ⟨hcu, hcH⟩, by rw [hpc]; simp [hcZ, hz]⟩, ?_⟩
      intro hmem
      have := (mem_filter.1 (mem_erase.1 hmem).2).2
      apply this
      rw [hpc]
      simp [hcZ]
    obtain ⟨hc1a, hc1b⟩ := hcut c₁ h1 hne1 hc1 hp1
    obtain ⟨hc2a, hc2b⟩ := hcut c₂ h2 hne2 hc2 hp2
    have hne12 : c₁ ≠ c₂ := by
      intro e
      obtain ⟨v, hv⟩ := hH.nonempty c₁ h1
      exact disjoint_left.1 hd hv (e ▸ hv)
    have hsub : insert c₁ (insert c₂ ((cutSet H (Z.erase z)).erase z)) ⊆ cutSet H Z := by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact hc1a
      rcases mem_insert.1 hu with rfl | hu
      · exact hc2a
      · exact hA hu
    have := card_le_card hsub
    rw [card_insert_of_notMem, card_insert_of_notMem hc2b] at this
    · unfold cutCard; omega
    · rw [mem_insert]
      rintro (h | h)
      · exact hne12 h
      · exact hc1b h
  · rw [ite_eq_right hint, add_zero]
    exact card_le_card hA

lemma cut_erase_le (Z : Finset (Finset V)) (z : Finset V) :
    cutCard H (Z.erase z) ≤ ((cutSet H (Z.erase z)).erase z).card + 1 := by
  unfold cutCard
  have := pred_card_le_card_erase (s := cutSet H (Z.erase z)) (a := z)
  omega

/-- A nonempty set of internal nodes has at least `|Z| + 1` boundary edges. -/
lemma card_le_cut_internal : ∀ n, ∀ Z : Finset (Finset V), Z.card = n → Z ⊆ H →
    Z.Nonempty → (∀ z ∈ Z, 1 < z.card) → Z.card + 1 ≤ cutCard H Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hn hZH hne hint
  obtain ⟨z, hz, hmin⟩ := exists_min_image Z Finset.card hne
  have hlow : ∀ c ∈ Z, ¬ c ⊂ z := fun c hc hcz => by
    have := card_lt_card hcz
    have := hmin c hc
    omega
  have key := cut_remove_lowest hH hz (hZH hz) hlow
  rw [ite_eq_left (hint z hz)] at key
  by_cases he : (Z.erase z).Nonempty
  · have hcard : (Z.erase z).card = Z.card - 1 := card_erase_of_mem hz
    have hpos : 0 < Z.card := card_pos.2 hne
    have ih' := ih _ (by omega) (Z.erase z) rfl ((erase_subset _ _).trans hZH) he
      (fun c hc => hint c (mem_of_mem_erase hc))
    have := cut_erase_le hH Z z
    omega
  · have : Z = {z} := by
      rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at he
      rcases he with he | he
      · exact absurd he hne.ne_empty
      · exact he
    subst this
    rw [card_singleton]
    omega

/-- A nonempty set of nodes with at most one leaf has at least `|Z| - 1` boundary edges. -/
lemma card_le_cut_add_one {Z : Finset (Finset V)} (hZH : Z ⊆ H) (hne : Z.Nonempty)
    (hleaf : ∀ a ∈ Z, ∀ b ∈ Z, a.card ≤ 1 → b.card ≤ 1 → a = b) :
    Z.card ≤ cutCard H Z + 1 := by
  by_cases hall : ∀ z ∈ Z, 1 < z.card
  · have := card_le_cut_internal hH _ Z rfl hZH hne hall
    omega
  · push Not at hall
    obtain ⟨z, hz, hz1⟩ := hall
    have hlow : ∀ c ∈ Z, ¬ c ⊂ z := fun c hc hcz => by
      have := card_lt_card hcz
      have := hH.card_pos (hZH hc)
      omega
    have key := cut_remove_lowest hH hz (hZH hz) hlow
    rw [ite_eq_right (by omega), add_zero] at key
    by_cases he : (Z.erase z).Nonempty
    · have hint : ∀ c ∈ Z.erase z, 1 < c.card := by
        intro c hc
        obtain ⟨hcz, hcZ⟩ := mem_erase.1 hc
        by_contra h1
        exact hcz (hleaf c hcZ z hz (by omega) hz1)
      have := card_le_cut_internal hH _ (Z.erase z) rfl ((erase_subset _ _).trans hZH) he hint
      have hcard : (Z.erase z).card = Z.card - 1 := card_erase_of_mem hz
      have hpos : 0 < Z.card := card_pos.2 hne
      have := cut_erase_le hH Z z
      omega
    · have : Z = {z} := by
        rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at he
        rcases he with he | he
        · exact absurd he hne.ne_empty
        · exact he
      subst this
      rw [card_singleton]
      omega

end Fiber

/-- **Lemma 6.1, the fiber bound.** Under a placement of congestion at most `p`, at most
`3p + 1` nodes of `U` are placed at each node of `T`. -/
theorem fiber_le (T U : Layout V) {p : ℕ} {π : Finset V → Finset V}
    (hπ : IsPlacement T.clusters U.clusters π)
    (hc : ∀ t ∈ T.clusters, t ≠ univ → congestion U.clusters π t ≤ p) :
    ∀ t ∈ T.clusters, (U.clusters.filter fun u => π u = t).card ≤ 3 * p + 1 := by
  intro t ht
  have hT := T.isHier
  have hU := U.isHier
  set Z := U.clusters.filter fun u => π u = t with hZdef
  by_cases hne : Z.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]; exact Nat.zero_le _
  have hZH : Z ⊆ U.clusters := filter_subset _ _
  have hleaf : ∀ a ∈ Z, ∀ b ∈ Z, a.card ≤ 1 → b.card ≤ 1 → a = b := by
    intro a ha b hb h1 h2
    obtain ⟨haH, hat⟩ := mem_filter.1 ha
    obtain ⟨hbH, hbt⟩ := mem_filter.1 hb
    obtain ⟨x, rfl⟩ := card_eq_one.1 (show a.card = 1 by have := hU.card_pos haH; omega)
    obtain ⟨y, rfl⟩ := card_eq_one.1 (show b.card = 1 by have := hU.card_pos hbH; omega)
    rw [hπ.2] at hat
    rw [hπ.2] at hbt
    rw [hat, hbt]
  have h1 := card_le_cut_add_one hU hZH hne hleaf
  -- every boundary edge of the fiber crosses an edge of `T` at `t`
  set E : Finset V → Finset (Finset V) := fun s => (U.clusters.erase univ).filter
    fun u => ¬ (π u ⊆ s ↔ π (IsHier.par U.clusters u) ⊆ s) with hE
  have hEc : ∀ s ∈ T.clusters, s ≠ univ → (E s).card ≤ p := fun s hs hsu => hc s hs hsu
  have hbound : (cutSet U.clusters Z).card ≤ 3 * p := by
    by_cases hint : 1 < t.card
    · obtain ⟨c₁, h1', c₂, h2', hd, hu⟩ := hT.binary t ht hint
      have hc1 : c₁ ⊂ t := hu ▸ hT.ssubset_of_child_left h2' hd
      have hc2 : c₂ ⊂ t := hu ▸ hT.ssubset_of_child_right h1' hd
      have hsub : cutSet U.clusters Z ⊆
          ((if t ≠ univ then E t else ∅) ∪ E c₁) ∪ E c₂ := by
        intro u hu'
        obtain ⟨hue, hcut⟩ := mem_filter.1 hu'
        obtain ⟨hune, huH⟩ := mem_erase.1 hue
        have hpH := (hU.par_spec huH hune).1
        have hπu := hπ.1 u huH
        have hπp := hπ.1 _ hpH
        -- one end is placed at `t`, the other at `b ≠ t`
        have key : ∀ a b : Finset V, a = t → b ∈ T.clusters → b ≠ t →
            (¬ (a ⊆ t ↔ b ⊆ t) ∧ t ≠ univ) ∨ ¬ (a ⊆ c₁ ↔ b ⊆ c₁) ∨ ¬ (a ⊆ c₂ ↔ b ⊆ c₂) := by
          intro a b hat hb hbt
          subst hat
          by_cases hbsub : b ⊆ a
          · have hbs : b ⊂ a := Finset.ssubset_iff_subset_ne.2 ⟨hbsub, hbt⟩
            rcases hT.subset_child h1' h2' hu hb hbs with hb1 | hb2
            · right; left
              exact fun hiff => hc1.2 (hiff.2 hb1)
            · right; right
              exact fun hiff => hc2.2 (hiff.2 hb2)
          · left
            refine ⟨fun hiff => hbsub (hiff.1 subset_rfl), fun e => hbsub (e ▸ subset_univ b)⟩
        have hZu : u ∈ Z ↔ π u = t := by simp [hZdef, huH]
        have hZp : IsHier.par U.clusters u ∈ Z ↔ π (IsHier.par U.clusters u) = t := by
          simp [hZdef, hpH]
        rw [hZu, hZp] at hcut
        have hor : (π u = t ∧ π (IsHier.par U.clusters u) ≠ t) ∨
            (π (IsHier.par U.clusters u) = t ∧ π u ≠ t) := by tauto
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases key _ _ ha hπp hb with ⟨h, htu⟩ | h | h
          · exact mem_union_left _ (mem_union_left _ (by rw [ite_eq_left htu]; exact mem_filter.2 ⟨hue, h⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hue, h⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hue, h⟩)
        · rcases key _ _ ha hπu hb with ⟨h, htu⟩ | h | h
          · exact mem_union_left _ (mem_union_left _ (by
              rw [ite_eq_left htu]; exact mem_filter.2 ⟨hue, fun hh => h hh.symm⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hue, fun hh => h hh.symm⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hue, fun hh => h hh.symm⟩)
      have hc1u : c₁ ≠ univ := fun e => hc1.2 (e ▸ subset_univ t)
      have hc2u : c₂ ≠ univ := fun e => hc2.2 (e ▸ subset_univ t)
      have e0 : (if t ≠ univ then E t else ∅).card ≤ p := by
        split_ifs with htu
        · exact hEc t ht htu
        · simp
      calc (cutSet U.clusters Z).card ≤ (((if t ≠ univ then E t else ∅) ∪ E c₁) ∪ E c₂).card :=
            card_le_card hsub
        _ ≤ ((if t ≠ univ then E t else ∅) ∪ E c₁).card + (E c₂).card := card_union_le _ _
        _ ≤ (if t ≠ univ then E t else ∅).card + (E c₁).card + (E c₂).card :=
            Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ p + p + p := Nat.add_le_add (Nat.add_le_add e0 (hEc c₁ h1' hc1u)) (hEc c₂ h2' hc2u)
        _ = 3 * p := by ring
    · -- `t` is a leaf: every boundary edge crosses the edge above `t`
      have hsub : cutSet U.clusters Z ⊆ E t := by
        intro u hu'
        obtain ⟨hue, hcut⟩ := mem_filter.1 hu'
        obtain ⟨hune, huH⟩ := mem_erase.1 hue
        have hpH := (hU.par_spec huH hune).1
        have hZu : u ∈ Z ↔ π u = t := by simp [hZdef, huH]
        have hZp : IsHier.par U.clusters u ∈ Z ↔ π (IsHier.par U.clusters u) = t := by
          simp [hZdef, hpH]
        rw [hZu, hZp] at hcut
        have hsmall : ∀ b ∈ T.clusters, b ⊆ t → b = t := fun b hb hbt =>
          Finset.eq_of_subset_of_card_le hbt (by have := hT.card_pos hb; omega)
        refine mem_filter.2 ⟨hue, fun hiff => hcut ⟨fun ha => ?_, fun hb => ?_⟩⟩
        · exact hsmall _ (hπ.1 _ hpH) (hiff.1 (ha ▸ subset_rfl))
        · exact hsmall _ (hπ.1 _ huH) (hiff.2 (hb ▸ subset_rfl))
      by_cases htu : t = univ
      · -- a single vertex: no edges at all
        have : cutSet U.clusters Z = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro u hu'
          have hEt := hsub hu'
          obtain ⟨hue, hcut⟩ := mem_filter.1 hEt
          apply hcut
          rw [htu]
          simp
        rw [this, card_empty]
        exact Nat.zero_le _
      · exact (card_le_card hsub).trans ((hEc t ht htu).trans (by omega))
  unfold cutCard at h1
  omega

end CwApprox

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 6.1.** `λ_U(X) ≤ p` for every cluster `X` of `T` if and only if some placement of
`U` on `T` has congestion at most `p` on every edge of `T`. -/
theorem routing_iff (T U : Layout V) (p : ℕ) :
    (∀ X ∈ T.clusters, sepCost U X ≤ p) ↔
      ∃ π, IsPlacement T.clusters U.clusters π ∧
        ∀ t ∈ T.clusters, t ≠ univ → congestion U.clusters π t ≤ p :=
  ⟨exists_placement T U, fun ⟨_, hπ, hc⟩ => sepCost_le_of_placement T U hπ hc⟩

end CwApprox
