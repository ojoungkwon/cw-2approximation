import CwApprox.DP

/-!
# The merge is correct (Claim 6.7)

For choices `χ₀` restricted to the subtree of `t` (`χ = sel (subT t) χ₀`) satisfying the local
conditions and consistency below `t`, the state at `t` is obtained by `merge` from the local
choice at `t` and the states at the children (`merge_eq`), and the closed walks with exactly one
marked arc in `J_t` are detected by `MergeOK` (`bad_iff`).
-/

open Finset Relation

namespace CwApprox

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

/-- The hypotheses of the merge at `t`. -/
structure MergeHyp (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (t : Finset V) (χ₀ : Config V b) : Prop where
  hT : IsHier univ HT
  hl : OrderedChildren HT leftT
  ht : t ∈ HT
  loc : ∀ r ∈ HT, r ⊆ t → (sel HT (subT HT t) fun _ => χ₀).LocOK HT p r
  cons : ∀ s ∈ HT, s ⊂ t → (sel HT (subT HT t) fun _ => χ₀).ConsEdge s

variable {t : Finset V} {χ₀ : Config V b} (h : MergeHyp HT leftT p t χ₀)
include h

omit [Nonempty V] in
lemma MergeHyp.tidy : (sel HT (subT HT t) fun _ => χ₀).Tidy HT p := by
  refine ⟨fun z hz => (h.loc _ hz.1.1 hz.1.2).valid z rfl hz, fun z z' hz => ?_⟩
  have hr := hz.1
  obtain ⟨k1, k2, k3, -⟩ := (h.loc _ hr.1 hr.2).loc z z' rfl hz
  exact ⟨k1, k2, k3⟩

omit [Nonempty V] in
lemma MergeHyp.kid_sub {cc : Bool} (hc : 1 < t.card) : kid leftT t cc ∈ subT HT t :=
  ⟨(kid_spec h.hT h.hl h.ht hc cc).1, (kid_spec h.hT h.hl h.ht hc cc).2.1.1⟩

omit [Nonempty V] in
lemma MergeHyp.nodeKids_sub : nodeKids leftT t ⊆ subT HT t := by
  rintro r (rfl | ⟨hc, rfl | rfl⟩)
  · exact ⟨h.ht, subset_rfl⟩
  · exact h.kid_sub hc
  · exact h.kid_sub hc

omit [Nonempty V] in
lemma MergeHyp.subT_kid_sub {cc : Bool} (hc : 1 < t.card) :
    subT HT (kid leftT t cc) ⊆ subT HT t :=
  fun _ ⟨h1, h2⟩ => ⟨h1, h2.trans (kid_spec h.hT h.hl h.ht hc cc).2.1.1⟩

omit [DecidableRel G.Adj] in
/-- The glued local choices are the restriction to `t` and its children. -/
lemma MergeHyp.glue_eq (ET : ClassEnc G HT leftT w) :
    glue HT leftT t (sel HT {t} fun _ => χ₀) (fun cc => stateOf HT p ET (kid leftT t cc) χ₀) =
      sel HT (nodeKids leftT t) fun _ => χ₀ := by
  unfold glue
  rw [← sel_pointwise (nodeKids leftT t) χ₀]
  apply sel_congr_fun
  rintro r (hr | ⟨hc, hr | hr⟩)
  · rw [ite_eq_left hr, hr]
  · have hne : r ≠ t := hr ▸ (kid_spec h.hT h.hl h.ht hc true).2.1.ne
    rw [ite_eq_right hne, ite_eq_left hr, hr]; rfl
  · have hne : r ≠ t := hr ▸ (kid_spec h.hT h.hl h.ht hc false).2.1.ne
    have hne' : r ≠ kid leftT t true := by
      rw [hr]; simp only [kid]; exact h.hl.left_ne h.ht hc
    rw [ite_eq_right hne, ite_eq_right hne', hr]; rfl

omit [Nonempty V] in
/-- The subtree restriction agrees with the glued choices at `t`, its children, and outside
the subtree. -/
lemma MergeHyp.agree_glue :
    AgreeOn HT (nodeKids leftT t ∪ (subT HT t)ᶜ) (sel HT (subT HT t) fun _ => χ₀)
      (sel HT (nodeKids leftT t) fun _ => χ₀) :=
  (agree_sel_sel h.nodeKids_sub subset_rfl).union (agree_sel_out _ _ fun _r hr => ⟨hr, fun h' => hr (h.nodeKids_sub h')⟩)

omit [Nonempty V] in
lemma MergeHyp.agree_kid {cc : Bool} (hc : 1 < t.card) :
    AgreeOn HT (subT HT (kid leftT t cc) ∪ (subT HT t)ᶜ) (sel HT (subT HT t) fun _ => χ₀)
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) :=
  (agree_sel_sel (h.subT_kid_sub hc) subset_rfl).union
    (agree_sel_out _ _ fun _r hr => ⟨hr, fun h' => hr (h.subT_kid_sub hc h')⟩)

omit [Nonempty V] in
lemma MergeHyp.par_sup {s : Finset V} : s ⊆ IsHier.par HT s := by
  unfold IsHier.par
  exact Finset.le_inf fun M hM => (mem_filter.1 hM).2.1

/-- The partner of a position at `t` lies at `t`, a child of `t`, or outside the subtree. -/
lemma MergeHyp.partner_t {u : Pos V} (hu : u.host HT = t) :
    u.partner.host HT ∈ nodeKids leftT t ∪ (subT HT t)ᶜ := by
  cases u with
  | tgt r i => exact Or.inl (Or.inl hu)
  | lo s i =>
    have hs : s = t := hu
    subst hs
    by_cases hp : IsHier.par HT s ∈ subT HT s
    · left; left
      exact subset_antisymm hp.2 h.par_sup
    · exact Or.inr hp
  | up s i =>
    have hs : IsHier.par HT s = t := hu
    by_cases hsT : s ∈ subT HT t
    · left
      show s ∈ nodeKids leftT t
      by_cases hst : s = t
      · exact Or.inl hst
      · have hsu : s ≠ univ := by
          intro e; apply hst
          have h1 : s ⊆ IsHier.par HT s := h.par_sup
          rw [hs, e] at h1
          rw [e]
          exact subset_antisymm h1 (subset_univ t)
        obtain ⟨-, hc, -, hk⟩ := hArc_child h.hT h.hl ⟨hsT.1, hsu, hs⟩
        right
        refine ⟨hc, ?_⟩
        rcases hk with hk | hk
        · left; simp only [kid, ite_true]; exact hk
        · right; simp only [kid]; exact hk
    · exact Or.inr hsT

/-- The arcs of `H` at `t` agree with those of the glued choices. -/
lemma MergeHyp.harc_t {u v : Pos V} (huv : u.host HT = t ∨ v.host HT = t) :
    (sel HT (subT HT t) fun _ => χ₀).harc u v ↔ (sel HT (nodeKids leftT t) fun _ => χ₀).harc u v := by
  rcases huv with hu | hv
  · exact (harc_congr' (sel_sameHost _ _) (sel_sameHost _ _) h.agree_glue
      (Or.inl (Or.inl hu)) (h.partner_t hu) v).1
  · exact (harc_congr' (sel_sameHost _ _) (sel_sameHost _ _) h.agree_glue
      (Or.inl (Or.inl hv)) (h.partner_t hv) u).2

lemma MergeHyp.partner_kid {cc : Bool} (hc : 1 < t.card) {u : Pos V}
    (hu : u.host HT ∈ subT HT (kid leftT t cc)) :
    u.partner.host HT ∈ subT HT (kid leftT t cc) ∪ (subT HT t)ᶜ ∨
      ∃ i, u = .lo (kid leftT t cc) i := by
  obtain ⟨hkH, hkt, -⟩ := kid_spec h.hT h.hl h.ht hc cc
  cases u with
  | tgt r i => exact Or.inl (Or.inl hu)
  | lo s i =>
    obtain ⟨hs, hsk⟩ := hu
    by_cases he : s = kid leftT t cc
    · exact Or.inr ⟨i, by rw [he]⟩
    · have hss : s ⊂ kid leftT t cc := Finset.ssubset_iff_subset_ne.2 ⟨hsk, he⟩
      have hsu : s ≠ univ := fun e => hss.2 (e ▸ subset_univ _)
      exact Or.inl (Or.inl ⟨(h.hT.par_spec hs hsu).1, par_subset_of_ssubset hkH hss⟩)
  | up s i =>
    obtain ⟨hp, hpk⟩ := hu
    by_cases hs : s ∈ HT
    · exact Or.inl (Or.inl ⟨hs, h.par_sup.trans hpk⟩)
    · exact Or.inl (Or.inr fun h' => hs h'.1)

omit h [Nonempty V] [NeZero b] in
lemma no_harc {χ : Config V b} (sh : SameHost HT χ) {u v : Pos V} (hh : v.host HT ≠ u.host HT)
    (hp : v ≠ u.partner) : ¬ χ.harc u v ∧ ¬ χ.harc v u := by
  have hp' : u ≠ v.partner := fun e => hp (by rw [e, Pos.partner_partner])
  refine ⟨?_, ?_⟩
  · rintro ((hl | ⟨-, e, -⟩) | (hl | ⟨-, e, -⟩))
    · exact hh (sh u v hl)
    · exact hp e
    · exact hh (sh u v hl)
    · exact hp' e
  · rintro ((hl | ⟨-, e, -⟩) | (hl | ⟨-, e, -⟩))
    · exact hh (sh v u hl).symm
    · exact hp' e
    · exact hh (sh v u hl).symm
    · exact hp e

/-- Below a child, the arcs of `H` agree with those of the child's subtree (consistency at the
edge above the child). -/
lemma MergeHyp.harc_kid_one {cc : Bool} (hc : 1 < t.card) {u : Pos V}
    (hu : u.host HT ∈ subT HT (kid leftT t cc)) (v : Pos V) :
    ((sel HT (subT HT t) fun _ => χ₀).harc u v ↔
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀).harc u v) ∧
    ((sel HT (subT HT t) fun _ => χ₀).harc v u ↔
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀).harc v u) := by
  obtain ⟨hkH, hkt, hka⟩ := kid_spec h.hT h.hl h.ht hc cc
  have hag := h.agree_kid (cc := cc) hc
  have s1 := sel_sameHost (HT := HT) (subT HT t) fun _ => χ₀
  have s2 := sel_sameHost (HT := HT) (subT HT (kid leftT t cc)) fun _ => χ₀
  rcases h.partner_kid hc hu with hp | ⟨i, rfl⟩
  · exact harc_congr' s1 s2 hag (Or.inl hu) hp v
  · by_cases hv : v.host HT ∈ subT HT (kid leftT t cc) ∪ (subT HT t)ᶜ
    · exact ⟨harc_congr hag (Or.inl hu) hv, harc_congr hag hv (Or.inl hu)⟩
    · by_cases hvp : v = .up (kid leftT t cc) i
      · subst hvp
        -- the edge above the child: consistency
        have hcons := h.cons _ hkH hkt i
        have hpar : IsHier.par HT (kid leftT t cc) = t := hka.2.2
        have hne : IsHier.par HT (kid leftT t cc) ≠ kid leftT t cc := by
          rw [hpar]; exact hkt.ne'
        have hloT : kid leftT t cc ∈ subT HT t := h.kid_sub hc
        have hupT : t ∈ subT HT t := ⟨h.ht, subset_rfl⟩
        have hupK : t ∉ subT HT (kid leftT t cc) := fun h' => hkt.2 h'.2
        have hloK : kid leftT t cc ∈ subT HT (kid leftT t cc) := ⟨hkH, subset_rfl⟩
        simp only [sel, Pos.host, hpar, hloT, hupT, true_and] at hcons
        have hlu : ∀ (X : Config V b), SameHost HT X →
            (X.harc (.lo (kid leftT t cc) i) (.up (kid leftT t cc) i) ↔
              (X.act (.lo (kid leftT t cc) i) ∧ X.out (.lo (kid leftT t cc) i)) ∨
              (X.act (.up (kid leftT t cc) i) ∧ ¬ X.out (.up (kid leftT t cc) i))) ∧
            (X.harc (.up (kid leftT t cc) i) (.lo (kid leftT t cc) i) ↔
              (X.act (.up (kid leftT t cc) i) ∧ X.out (.up (kid leftT t cc) i)) ∨
              (X.act (.lo (kid leftT t cc) i) ∧ ¬ X.out (.lo (kid leftT t cc) i))) := by
          intro X sh
          have n1 : ¬ X.loc (.lo (kid leftT t cc) i) (.up (kid leftT t cc) i) := fun hl =>
            hne (sh _ _ hl)
          have n2 : ¬ X.loc (.up (kid leftT t cc) i) (.lo (kid leftT t cc) i) := fun hl =>
            hne (sh _ _ hl).symm
          simp only [harc, outN, inN, n1, n2, false_or, Pos.partner, Pos.IsPort, true_and]
        rw [(hlu _ s1).1, (hlu _ s2).1, (hlu _ s1).2, (hlu _ s2).2]
        simp only [sel, Pos.host, hpar, hloT, hupT, hupK, hloK, true_and, false_and,
          and_false, or_false, false_or] at hcons ⊢
        constructor <;> tauto
      · have hh : v.host HT ≠ (Pos.lo (kid leftT t cc) i).host HT := fun e =>
          hv (by rw [e]; exact Or.inl hu)
        exact ⟨iff_of_false (no_harc s1 hh hvp).1 (no_harc s2 hh hvp).1,
          iff_of_false (no_harc s1 hh hvp).2 (no_harc s2 hh hvp).2⟩

lemma MergeHyp.harc_kid {cc : Bool} (hc : 1 < t.card) {u v : Pos V}
    (huv : u.host HT ∈ subT HT (kid leftT t cc) ∨ v.host HT ∈ subT HT (kid leftT t cc)) :
    (sel HT (subT HT t) fun _ => χ₀).harc u v ↔
      (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀).harc u v := by
  rcases huv with hu | hv
  · exact (h.harc_kid_one hc hu v).1
  · exact (h.harc_kid_one hc hv u).2

variable (ET : ClassEnc G HT leftT w)

omit [DecidableRel G.Adj] in
lemma MergeHyp.cmp_t (e : Bool) {ω ω' : CV V w b} {j : ℕ} (hN : carC HT ω = t ∨ carC HT ω' = t) :
    cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e ω ω' j ↔
      cmpGraph ET (sel HT (nodeKids leftT t) fun _ => χ₀) e ω ω' j := by
  have hag := h.agree_glue.mono (show ({t} : Set (Finset V)) ⊆ _ from
    fun r hr => Or.inl (Or.inl hr))
  have hd : ∀ (χ₁ χ₂ : Config V b), AgreeOn HT {t} χ₁ χ₂ → ∀ z, z.host HT ∈ ({t} : Set _) →
      χ₁.φ z = χ₂.φ z ∧ χ₁.M z = χ₂.M z ∧ (∀ z', χ₁.isLeft z z' ↔ χ₂.isLeft z z') ∧
        χ₁.lab z = χ₂.lab z := fun χ₁ χ₂ ha z hz =>
    ⟨(ha z hz).2.2.2.2.1, (ha z hz).2.2.2.2.2.1, (ha z hz).2.2.2.1, (ha z hz).2.2.2.2.2.2⟩
  have hhat : ∀ (χ₁ χ₂ : Config V b), AgreeOn HT {t} χ₁ χ₂ → ∀ x, ({x} : Finset V) ∈ ({t} : Set _) →
      χ₁.hat HT x = χ₂.hat HT x := fun χ₁ χ₂ ha x hx => hat_congr (by
        rw [Set.mem_singleton_iff] at hx; rw [hx]; exact ha)
  constructor
  · exact cmp_congr ET e (fun u v huv => h.harc_t huv) (hd _ _ hag) (hhat _ _ hag) hN
  · exact cmp_congr ET e (fun u v huv => (h.harc_t huv).symm) (hd _ _ hag.symm)
      (hhat _ _ hag.symm) hN

omit [DecidableRel G.Adj] in
lemma MergeHyp.cmp_kid (e : Bool) {cc : Bool} (hc : 1 < t.card) {ω ω' : CV V w b} {j : ℕ}
    (hN : carC HT ω ∈ subT HT (kid leftT t cc) ∨ carC HT ω' ∈ subT HT (kid leftT t cc)) :
    cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e ω ω' j ↔
      cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e ω ω' j := by
  have hag := (h.agree_kid (cc := cc) hc).mono
    (show subT HT (kid leftT t cc) ⊆ _ from Set.subset_union_left)
  have hd : ∀ (χ₁ χ₂ : Config V b), AgreeOn HT (subT HT (kid leftT t cc)) χ₁ χ₂ → ∀ z,
      z.host HT ∈ subT HT (kid leftT t cc) → χ₁.φ z = χ₂.φ z ∧ χ₁.M z = χ₂.M z ∧
        (∀ z', χ₁.isLeft z z' ↔ χ₂.isLeft z z') ∧ χ₁.lab z = χ₂.lab z := fun χ₁ χ₂ ha z hz =>
    ⟨(ha z hz).2.2.2.2.1, (ha z hz).2.2.2.2.2.1, (ha z hz).2.2.2.1, (ha z hz).2.2.2.2.2.2⟩
  have hhat : ∀ (χ₁ χ₂ : Config V b), AgreeOn HT (subT HT (kid leftT t cc)) χ₁ χ₂ → ∀ x,
      ({x} : Finset V) ∈ subT HT (kid leftT t cc) → χ₁.hat HT x = χ₂.hat HT x :=
    fun χ₁ χ₂ ha x hx => hat_congr (ha.mono (by rintro r rfl; exact hx))
  constructor
  · exact cmp_congr ET e (fun u v huv => h.harc_kid hc huv) (hd _ _ hag) (hhat _ _ hag) hN
  · exact cmp_congr ET e (fun u v huv => (h.harc_kid hc huv).symm) (hd _ _ hag.symm)
      (hhat _ _ hag.symm) hN

lemma MergeHyp.Jk_eq {cc : Bool} (hc : 1 < t.card) {Ω : Type*} (car : Ω → Finset V) :
    Jk HT leftT car t cc = Jt HT car (kid leftT t cc) := by
  ext ω; simp [Jk, Jt, hc]

/-- The auxiliary graph for `𝒫_t` computed from the states is the one of the subtree. -/
lemma MergeHyp.auxH_eq :
    MGraph.auxL (MGraph.childReach (hG (sel HT (subT HT t) fun _ => χ₀))
        (Jk HT leftT (Pos.host HT) t) (Bk leftT (Pos.host HT) t))
      (MGraph.locArcs (hG (sel HT (subT HT t) fun _ => χ₀)) (Jt HT (Pos.host HT) t)
        (Bt (Pos.host HT) t)) =
    mergeH HT leftT t (sel HT {t} fun _ => χ₀) (fun cc => stateOf HT p ET (kid leftT t cc) χ₀) := by
  unfold mergeH
  rw [h.glue_eq ET]
  congr 1
  · funext cc z z' j
    apply propext
    simp only [MGraph.childReach, Bk, stateOf, Set.mem_ofPred_eq, Bt]
    constructor
    · rintro ⟨⟨hc, hz⟩, ⟨-, hz'⟩, hw⟩
      have hj : j = 0 := by
        have := MGraph.walk_zero_layer ((hG_undirected _).restrict _) hw; simpa using this
      subst hj
      refine ⟨hc, rfl, hz, hz', ?_⟩
      rw [h.Jk_eq hc] at hw
      rwa [MGraph.restrict_congr (S := Jt HT (Pos.host HT) (kid leftT t cc))
        (A' := hG (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀))
        (fun u v j (hu : u ∈ Jt HT (Pos.host HT) (kid leftT t cc))
          (hv : v ∈ Jt HT (Pos.host HT) (kid leftT t cc)) => by
          unfold hG; rw [h.harc_kid hc (Or.inl ⟨hu.1, hu.2⟩), h.harc_kid hc (Or.inl ⟨hv.1, hv.2⟩)])]
        at hw
    · rintro ⟨hc, rfl, hz, hz', hw⟩
      refine ⟨⟨hc, hz⟩, ⟨hc, hz'⟩, ?_⟩
      rw [h.Jk_eq hc]
      rwa [MGraph.restrict_congr (S := Jt HT (Pos.host HT) (kid leftT t cc))
        (A' := hG (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀))
        (fun u v j (hu : u ∈ Jt HT (Pos.host HT) (kid leftT t cc))
          (hv : v ∈ Jt HT (Pos.host HT) (kid leftT t cc)) => by
          unfold hG; rw [h.harc_kid hc (Or.inl ⟨hu.1, hu.2⟩), h.harc_kid hc (Or.inl ⟨hv.1, hv.2⟩)])]
  · apply MGraph.locArcs_congr
    intro u v j _ _ huv
    unfold hG
    rw [h.harc_t huv, h.harc_t huv.symm]

/-- The auxiliary graph for a comparison graph computed from the states is the one of the
subtree. -/
lemma MergeHyp.auxQ_eq (e : Bool)
    (hreach : ∀ cc, 1 < t.card → ∀ u v j, (stateOf HT p ET (kid leftT t cc) χ₀).reach e u v j ↔
      u ∈ Bt (carC HT) (kid leftT t cc) ∧ v ∈ Bt (carC HT) (kid leftT t cc) ∧
      MGraph.walk (MGraph.restrict (cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e)
        (Jt HT (carC HT) (kid leftT t cc))) (u, 0) (v, j)) :
    MGraph.auxL (MGraph.childReach (cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e)
        (Jk HT leftT (carC HT) t) (Bk leftT (carC HT) t))
      (MGraph.locArcs (cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e) (Jt HT (carC HT) t)
        (Bt (carC HT) t)) =
    mergeQ HT leftT ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀) e := by
  unfold mergeQ
  rw [h.glue_eq ET]
  congr 1
  · funext cc u v j
    apply propext
    constructor
    · rintro ⟨⟨hc, hu⟩, ⟨-, hv⟩, hw⟩
      refine ⟨hc, (hreach cc hc u v j).2 ⟨hu, hv, ?_⟩⟩
      rw [h.Jk_eq hc] at hw
      rwa [MGraph.restrict_congr (S := Jt HT (carC HT) (kid leftT t cc))
        (A' := cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e)
        (fun ω ω' j (hω : ω ∈ Jt HT (carC HT) (kid leftT t cc)) _ =>
          h.cmp_kid ET e hc (Or.inl ⟨hω.1, hω.2⟩))] at hw
    · rintro ⟨hc, hr⟩
      obtain ⟨hu, hv, hw⟩ := (hreach cc hc u v j).1 hr
      refine ⟨⟨hc, hu⟩, ⟨hc, hv⟩, ?_⟩
      rw [h.Jk_eq hc]
      rwa [MGraph.restrict_congr (S := Jt HT (carC HT) (kid leftT t cc))
        (A' := cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e)
        (fun ω ω' j (hω : ω ∈ Jt HT (carC HT) (kid leftT t cc)) _ =>
          h.cmp_kid ET e hc (Or.inl ⟨hω.1, hω.2⟩))]
  · apply MGraph.locArcs_congr
    intro u v j _ _ huv
    exact h.cmp_t ET e huv

omit [Nonempty V] in
lemma MergeHyp.splitH :
    MGraph.SplitHyp (hG (sel HT (subT HT t) fun _ => χ₀)) (Jt HT (Pos.host HT) t)
      (Bt (Pos.host HT) t) (Jk HT leftT (Pos.host HT) t) (Bk leftT (Pos.host HT) t) :=
  treeSplit h.hT h.hl h.ht (hG_local h.hT h.tidy)

omit [DecidableRel G.Adj] in
lemma MergeHyp.splitQ (e : Bool) :
    MGraph.SplitHyp (cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e) (Jt HT (carC HT) t)
      (Bt (carC HT) t) (Jk HT leftT (carC HT) t) (Bk leftT (carC HT) t) :=
  treeSplit h.hT h.hl h.ht (cmp_local ET h.hT h.tidy e)

/-- The partition `𝒫_t` is computed correctly. -/
lemma MergeHyp.part_eq (z z' : Pos V) :
    (stateOf HT p ET t χ₀).part z z' ↔ (merge HT leftT p ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀)).part z z' := by
  show (z.host HT = t ∧ z'.host HT = t ∧ _) ↔ (z.host HT = t ∧ z'.host HT = t ∧ _)
  rw [← h.auxH_eq ET]
  constructor
  · rintro ⟨hz, hz', hw⟩
    exact ⟨hz, hz', (MGraph.split_walk_iff h.splitH (Or.inl hz) (Or.inl hz') 0).1 hw⟩
  · rintro ⟨hz, hz', hw⟩
    exact ⟨hz, hz', (MGraph.split_walk_iff h.splitH (Or.inl hz) (Or.inl hz') 0).2 hw⟩

/-- The relations `Reach_{t,j}` are computed correctly. -/
lemma MergeHyp.reach_eq (e : Bool) (u v : CV V w b) (j : ℕ) :
    (stateOf HT p ET t χ₀).reach e u v j ↔ (merge HT leftT p ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀)).reach e u v j := by
  show (u ∈ Bt (carC HT) t ∧ v ∈ Bt (carC HT) t ∧ _) ↔ (u ∈ Bt (carC HT) t ∧ v ∈ Bt (carC HT) t ∧ _)
  rw [← h.auxQ_eq ET e (fun _ _ _ _ _ => Iff.rfl)]
  constructor
  · rintro ⟨hu, hv, hw⟩
    exact ⟨hu, hv, (MGraph.split_walk_iff (h.splitQ ET e) (Or.inl hu) (Or.inl hv) j).1 hw⟩
  · rintro ⟨hu, hv, hw⟩
    exact ⟨hu, hv, (MGraph.split_walk_iff (h.splitQ ET e) (Or.inl hu) (Or.inl hv) j).2 hw⟩

/-- Closed walks with exactly one marked arc are detected by the merge test. -/
lemma MergeHyp.bad_iff (e : Bool)
    (hkids : ∀ cc, 1 < t.card → ¬ ∃ u ∈ Jt HT (carC HT) (kid leftT t cc), MGraph.walk
      (MGraph.restrict (cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e)
        (Jt HT (carC HT) (kid leftT t cc))) (u, 0) (u, 1)) :
    (∃ u ∈ Jt HT (carC HT) t, MGraph.walk (MGraph.restrict
      (cmpGraph ET (sel HT (subT HT t) fun _ => χ₀) e) (Jt HT (carC HT) t)) (u, 0) (u, 1)) ↔
    ∃ u ∈ MGraph.bset (Bt (carC HT) t) (Bk leftT (carC HT) t),
      MGraph.walk (mergeQ HT leftT ET t (sel HT {t} fun _ => χ₀)
        (fun cc => stateOf HT p ET (kid leftT t cc) χ₀) e) (u, 0) (u, 1) := by
  rw [← h.auxQ_eq ET e (fun _ _ _ _ _ => Iff.rfl)]
  apply MGraph.split_bad_iff (h.splitQ ET e)
  intro cc u hu hw
  have hc : 1 < t.card := hu.1
  rw [h.Jk_eq hc] at hu hw
  rw [MGraph.restrict_congr (S := Jt HT (carC HT) (kid leftT t cc))
    (A' := cmpGraph ET (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀) e)
    (fun ω ω' j (hω : ω ∈ Jt HT (carC HT) (kid leftT t cc)) _ =>
      h.cmp_kid ET e hc (Or.inl ⟨hω.1, hω.2⟩))] at hw
  exact hkids cc hc ⟨u, hu, hw⟩

lemma MergeHyp.Bk_eq {cc : Bool} (hc : 1 < t.card) {Ω : Type*} (car : Ω → Finset V) :
    Bk leftT car t cc = Bt car (kid leftT t cc) := by
  ext ω; simp [Bk, Bt, hc]

lemma MergeHyp.Jk_empty {cc : Bool} (hc : ¬ 1 < t.card) {Ω : Type*} (car : Ω → Finset V) :
    Jk HT leftT car t cc = ∅ := by
  ext ω; simp [Jk, hc]

omit [Nonempty V] in
/-- Arcs of `H` inside the subtree join active positions. -/
lemma MergeHyp.harc_act {u v : Pos V} (huv : (sel HT (subT HT t) fun _ => χ₀).harc u v)
    (hu : u.host HT ∈ subT HT t) (hv : v.host HT ∈ subT HT t) :
    (sel HT (subT HT t) fun _ => χ₀).act u ∧ (sel HT (subT HT t) fun _ => χ₀).act v := by
  have tid := h.tidy
  have key : ∀ z : Pos V, (sel HT (subT HT t) fun _ => χ₀).act z → z.IsPort →
      z.host HT ∈ subT HT t → z.partner.host HT ∈ subT HT t →
      (sel HT (subT HT t) fun _ => χ₀).act z.partner := by
    intro z hz hp hzh hpz
    have hval := tid.1 z hz
    cases z with
    | tgt _ _ => exact absurd hp id
    | lo s i =>
      obtain ⟨hs, hsu, -⟩ := hval
      have hst : s ⊂ t := lt_of_lt_of_le (h.hT.ssubset_par hs hsu) hpz.2
      exact ((h.cons s hs hst i).1).1 hz
    | up s i =>
      obtain ⟨hs, hsu, -⟩ := hval
      have hst : s ⊂ t := lt_of_lt_of_le (h.hT.ssubset_par hs hsu) hzh.2
      exact ((h.cons s hs hst i).1).2 hz
  rcases huv with (hl | ⟨hp, rfl, ha, -⟩) | (hl | ⟨hp, rfl, ha, -⟩)
  · exact ⟨(tid.2 _ _ hl).1, (tid.2 _ _ hl).2.1⟩
  · exact ⟨ha, key u ha hp hu hv⟩
  · exact ⟨(tid.2 _ _ hl).1, (tid.2 _ _ hl).2.1⟩
  · exact ⟨key v ha hp hv hu, ha⟩

omit [Nonempty V] in
lemma MergeHyp.mem_actF {z : Pos V} :
    z ∈ actF HT p (sel HT (subT HT t) fun _ => χ₀) ↔ (sel HT (subT HT t) fun _ => χ₀).act z := by
  classical
  simp only [actF, mem_filter, Pos.mem_all]
  exact ⟨fun h' => h'.2, fun h' => ⟨h.tidy.1 z h', h'⟩⟩

/-- The components of the child graphs. -/
lemma MergeHyp.comps_child (cc : Bool) :
    MGraph.compsOf (hG (sel HT (subT HT t) fun _ => χ₀)) (actF HT p (sel HT (subT HT t) fun _ => χ₀))
      (Jk HT leftT (Pos.host HT) t cc) (Bk leftT (Pos.host HT) t cc) =
    if 1 < t.card then MGraph.compsOf (hG (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀))
      (actF HT p (sel HT (subT HT (kid leftT t cc)) fun _ => χ₀))
      (Jt HT (Pos.host HT) (kid leftT t cc)) (Bt (Pos.host HT) (kid leftT t cc)) else 0 := by
  classical
  split_ifs with hc
  · rw [h.Jk_eq hc, h.Bk_eq hc]
    apply MGraph.compsOf_congr rfl
    · intro z hz
      have hk : z.host HT ∈ subT HT (kid leftT t cc) := ⟨hz.1, hz.2⟩
      have := (h.agree_kid (cc := cc) hc z (Or.inl hk)).1
      simp only [actF, mem_filter, this]
    · exact MGraph.restrict_congr (fun u v j (hu : u ∈ Jt HT (Pos.host HT) (kid leftT t cc))
        (hv : v ∈ Jt HT (Pos.host HT) (kid leftT t cc)) => by
          unfold hG
          rw [h.harc_kid hc (Or.inl ⟨hu.1, hu.2⟩), h.harc_kid hc (Or.inl ⟨hv.1, hv.2⟩)])
  · rw [h.Jk_empty hc, MGraph.compsOf_empty]

omit [DecidableRel G.Adj] in
/-- The component count is computed correctly. -/
lemma MergeHyp.comps_eq :
    (stateOf HT p ET t χ₀).comps = (merge HT leftT p ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀)).comps := by
  classical
  have hsplit := MGraph.split_comps (hG_undirected _) h.splitH
    (act := actF HT p (sel HT (subT HT t) fun _ => χ₀)) (by
      intro u v j huv' hu hv
      obtain ⟨-, huv | huv⟩ := huv'
      · exact ⟨h.mem_actF.2 (h.harc_act huv ⟨hu.1, hu.2⟩ ⟨hv.1, hv.2⟩).1,
          h.mem_actF.2 (h.harc_act huv ⟨hu.1, hu.2⟩ ⟨hv.1, hv.2⟩).2⟩
      · exact ⟨h.mem_actF.2 (h.harc_act huv ⟨hv.1, hv.2⟩ ⟨hu.1, hu.2⟩).2,
          h.mem_actF.2 (h.harc_act huv ⟨hv.1, hv.2⟩ ⟨hu.1, hu.2⟩).1⟩)
  rw [Fintype.sum_bool, h.comps_child true, h.comps_child false] at hsplit
  have hZ : (actF HT p (sel HT (subT HT t) fun _ => χ₀)).filter
        (· ∈ MGraph.bset (Bt (Pos.host HT) t) (Bk leftT (Pos.host HT) t)) =
      (actF HT p (glue HT leftT t (sel HT {t} fun _ => χ₀)
        (fun cc => stateOf HT p ET (kid leftT t cc) χ₀))).filter
        (· ∈ MGraph.bset (Bt (Pos.host HT) t) (Bk leftT (Pos.host HT) t)) := by
    rw [h.glue_eq ET]
    ext z
    simp only [mem_filter, actF]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hzn : z.host HT ∈ nodeKids leftT t := by
        rcases h3 with h3 | ⟨cc, hc, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨hc, by cases cc <;> simp_all⟩
      exact ⟨⟨h1, ((h.agree_glue z (Or.inl hzn)).1).1 h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hzn : z.host HT ∈ nodeKids leftT t := by
        rcases h3 with h3 | ⟨cc, hc, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨hc, by cases cc <;> simp_all⟩
      exact ⟨⟨h1, ((h.agree_glue z (Or.inl hzn)).1).2 h2⟩, h3⟩
  rw [hZ, h.auxH_eq ET] at hsplit
  show min 2 _ = min 2 _
  rw [hsplit]
  unfold mergeZ
  split_ifs with hc <;> simp only [stateOf] <;> omega

omit h [Nonempty V] in
lemma isRoot_sel (S : Set (Finset V)) (z : Pos V) :
    (sel HT S fun _ => χ₀).IsRoot z ↔ z.host HT ∈ S ∧ (χ₀.act z ∧ z.IsTgt ∧
      ∀ a : Pos V, a.host HT = z.host HT → ¬ χ₀.loc a z) := by
  simp only [IsRoot, sel]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, fun a ha hl => h4 a ⟨ha ▸ h1, ha.symm, hl⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, fun a ⟨_, ha, hl⟩ => h4 a ha.symm hl⟩

omit [DecidableRel G.Adj] in
/-- The root count is computed correctly. -/
lemma MergeHyp.roots_eq :
    (stateOf HT p ET t χ₀).roots = (merge HT leftT p ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀)).roots := by
  classical
  set R₀ : Pos V → Prop := fun z => χ₀.act z ∧ z.IsTgt ∧
    ∀ a : Pos V, a.host HT = z.host HT → ¬ χ₀.loc a z
  have hmem : ∀ (S : Set (Finset V)) (z : Pos V), z ∈ rootsF HT p (sel HT S fun _ => χ₀) ↔
      z ∈ Pos.all HT p ∧ z.host HT ∈ S ∧ R₀ z := by
    intro S z
    simp only [rootsF, mem_filter]
    exact and_congr_right (fun _ => isRoot_sel S z)
  show min 2 (rootsF HT p (sel HT (subT HT t) fun _ => χ₀)).card =
    min 2 ((if 1 < t.card then min 2 (rootsF HT p (sel HT (subT HT (kid leftT t true))
      fun _ => χ₀)).card + min 2 (rootsF HT p (sel HT (subT HT (kid leftT t false))
      fun _ => χ₀)).card else 0) + (rootsF HT p (sel HT {t} fun _ => χ₀)).card)
  split_ifs with hc
  · have hdk : ∀ cc, ∀ r ∈ subT HT (kid leftT t cc), r ≠ t := fun cc r hr e =>
      (kid_spec h.hT h.hl h.ht hc cc).2.1.2 (e ▸ hr.2)
    have hU : rootsF HT p (sel HT (subT HT t) fun _ => χ₀) =
        rootsF HT p (sel HT {t} fun _ => χ₀) ∪
          rootsF HT p (sel HT (subT HT (kid leftT t true)) fun _ => χ₀) ∪
          rootsF HT p (sel HT (subT HT (kid leftT t false)) fun _ => χ₀) := by
      ext z
      simp only [mem_union, hmem]
      constructor
      · rintro ⟨hz, ⟨h1, h2⟩, h3⟩
        by_cases he : z.host HT = t
        · exact Or.inl (Or.inl ⟨hz, he, h3⟩)
        · obtain ⟨cc, hcc⟩ := kid_cover h.hT h.hl h.ht hc h1
            (Finset.ssubset_iff_subset_ne.2 ⟨h2, he⟩)
          cases cc
          · exact Or.inr ⟨hz, ⟨h1, hcc⟩, h3⟩
          · exact Or.inl (Or.inr ⟨hz, ⟨h1, hcc⟩, h3⟩)
      · rintro ((⟨hz, h1, h3⟩ | ⟨hz, h1, h3⟩) | ⟨hz, h1, h3⟩)
        · exact ⟨hz, by rw [Set.mem_singleton_iff.1 h1]; exact ⟨h.ht, subset_rfl⟩, h3⟩
        · exact ⟨hz, h.subT_kid_sub hc h1, h3⟩
        · exact ⟨hz, h.subT_kid_sub hc h1, h3⟩
    have hd1 : Disjoint (rootsF HT p (sel HT {t} fun _ => χ₀))
        (rootsF HT p (sel HT (subT HT (kid leftT t true)) fun _ => χ₀)) := by
      rw [disjoint_left]
      intro z h1 h2
      rw [hmem] at h1 h2
      exact hdk true _ h2.2.1 h1.2.1
    have hd2 : Disjoint (rootsF HT p (sel HT {t} fun _ => χ₀) ∪
          rootsF HT p (sel HT (subT HT (kid leftT t true)) fun _ => χ₀))
        (rootsF HT p (sel HT (subT HT (kid leftT t false)) fun _ => χ₀)) := by
      rw [disjoint_left]
      intro z h12 h3
      rw [mem_union, hmem, hmem] at h12
      rw [hmem] at h3
      rcases h12 with ⟨-, h1, -⟩ | ⟨-, h2, -⟩
      · exact hdk false _ h3.2.1 h1
      · obtain ⟨x, hx⟩ := h.hT.nonempty _ h2.1
        have := kid_disj h.hl h.ht hc (show true ≠ false from Bool.noConfusion)
        exact disjoint_left.1 this (h2.2 hx) (h3.2.1.2 hx)
    rw [hU, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    omega
  · have hsub : subT HT t = {t} := by
      ext r
      simp only [subT, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr, hrt⟩
        have h1 := h.hT.card_pos hr
        have h2 := card_le_card hrt
        exact Finset.eq_of_subset_of_card_le hrt (by omega)
      · rintro rfl; exact ⟨h.ht, subset_rfl⟩
    rw [hsub]
    omega

omit [Fintype V] [DecidableEq V] [Nonempty V] [NeZero b] h in
lemma St.ext' {σ σ' : St V w b} (h1 : σ.loc = σ'.loc) (h2 : ∀ z z', σ.part z z' ↔ σ'.part z z')
    (h3 : σ.comps = σ'.comps) (h4 : σ.roots = σ'.roots)
    (h5 : ∀ e u v j, σ.reach e u v j ↔ σ'.reach e u v j) : σ = σ' := by
  cases σ; cases σ'
  simp only [St.mk.injEq]
  exact ⟨h1, funext fun z => funext fun z' => propext (h2 z z'), h3, h4,
    funext fun e => funext fun u => funext fun v => funext fun j => propext (h5 e u v j)⟩

/-- **Claim 6.7.** The state at `t` is the merge of the local choice at `t` and the states at
the children. -/
theorem MergeHyp.merge_eq :
    stateOf HT p ET t χ₀ = merge HT leftT p ET t (sel HT {t} fun _ => χ₀)
      (fun cc => stateOf HT p ET (kid leftT t cc) χ₀) :=
  St.ext' rfl (h.part_eq ET) (h.comps_eq ET) (h.roots_eq ET) (h.reach_eq ET)

end Config

end CwApprox
