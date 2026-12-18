import CwApprox.PortTree

/-!
# The layout represented by a port graph (Claim 6.4, `⇒`)

Let `χ` be consistent local choices giving a connected `H` with exactly one root.  Suppressing
the ports of `H` and identifying `x̂` with `x` gives a layout `U`: its clusters are the sets
`cl z` of leaves below the target positions `z` (`Good.layout`).  Placing each node of `U` at the
node of `T` hosting its target position gives a placement of congestion at most `p`, so
`λ_U(X) ≤ p` for every cluster `X` of `T` (`Good.sepCost_le`).  If the encoding on `H` defines
`G`, it gives a class encoding of `G` on `U` with `b` labels, so `U` has width at most `b`
(`Good.width_le`).
-/

open Finset Relation

namespace CwApprox

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {χ : Config V b}
  {HT : Finset (Finset V)} {p : ℕ}

open Classical in
/-- The leaves below a position. -/
noncomputable def cl (χ : Config V b) (HT : Finset (Finset V)) (z : Pos V) : Finset V :=
  univ.filter fun x => ReflTransGen χ.harc z (χ.hat HT x)

lemma mem_cl {z : Pos V} {x : V} : x ∈ χ.cl HT z ↔ ReflTransGen χ.harc z (χ.hat HT x) := by
  simp [cl]

/-- All positions strictly between `a` and `z` (and `a` itself, unless `a = z`) are ports. -/
def PortsFrom (χ : Config V b) (a z : Pos V) : Prop :=
  ∀ w, ReflTransGen χ.harc a w → ReflTransGen χ.harc w z → w ≠ z → w.IsPort

open Classical in
/-- The active target positions. -/
noncomputable def tgts (χ : Config V b) (HT : Finset (Finset V)) (p : ℕ) : Finset (Pos V) :=
  (Pos.all HT p).filter fun z => χ.act z ∧ z.IsTgt

/-- The encoding on `H`: identity maps at ports. -/
noncomputable def encH (χ : Config V b) : Enc (Pos V) (Fin b) where
  lab := χ.lab
  φ := open Classical in fun u c => if u.IsPort then id else χ.φ u c
  left := χ.isLeft
  M := χ.M

namespace Good

variable {ρ : Pos V} (hg : χ.Good HT p ρ) (hT : IsHier univ HT)
include hg hT

lemma mem_tgts {z : Pos V} : z ∈ χ.tgts HT p ↔ χ.act z ∧ z.IsTgt := by
  classical
  unfold tgts
  rw [mem_filter, Pos.mem_all]
  exact ⟨fun h => h.2, fun h => ⟨hg.valid.valid_of_act h.1, h⟩⟩

lemma cl_mono {z z' : Pos V} (h : ReflTransGen χ.harc z z') : χ.cl HT z' ⊆ χ.cl HT z := by
  intro x hx
  rw [mem_cl] at hx ⊢
  exact h.trans hx

lemma cl_root : χ.cl HT ρ = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_cl]
  exact hg.root_anc (hg.hat_act hT x)

lemma anc_hat_eq {z : Pos V} {x : V} (h : ReflTransGen χ.harc (χ.hat HT x) z) :
    z = χ.hat HT x := by
  rcases ReflTransGen.cases_head h with rfl | ⟨c, hc, -⟩
  · rfl
  · exact absurd hc (hg.hat_leaf hT x c)

lemma cl_hat (x : V) : χ.cl HT (χ.hat HT x) = {x} := by
  ext y
  rw [mem_cl, mem_singleton]
  constructor
  · intro h
    exact hg.hat_inj hT (hg.anc_hat_eq hT h)
  · rintro rfl; exact ReflTransGen.refl

lemma cl_nonempty {z : Pos V} (hz : χ.act z) : (χ.cl HT z).Nonempty := by
  obtain ⟨x, hx⟩ := hg.exists_hat_below hT hz
  exact ⟨x, mem_cl.2 hx⟩

lemma anc_of_cl {z z' : Pos V} {x : V} (h : x ∈ χ.cl HT z) (h' : x ∈ χ.cl HT z') :
    ReflTransGen χ.harc z z' ∨ ReflTransGen χ.harc z' z :=
  RTree.anc_total (R := hg.tree) (mem_cl.1 h) (mem_cl.1 h')

lemma not_leaf_of_anc {z z' : Pos V} (h : ReflTransGen χ.harc z z') (hne : z ≠ z') :
    ∃ c, χ.harc z c ∧ ReflTransGen χ.harc c z' := by
  rcases RTree.anc_cases (R := hg.tree) h with h1 | h1
  · exact absurd h1 hne
  · exact h1

lemma anc_ne_depth {z z' : Pos V} (h : ReflTransGen χ.harc z z') (hne : z ≠ z') :
    hg.tree.depth z < hg.tree.depth z' := by
  have := RTree.anc_depth (R := hg.tree) h
  by_contra hlt
  exact hne (RTree.anc_eq_of_depth (R := hg.tree) h (by omega))

/-- A non-leaf target is binary. -/
lemma out2 {z : Pos V} (hz : χ.act z) (ht : z.IsTgt) (hl : ¬ IsLeafOf χ.harc z) : χ.Out2 z := by
  have hc := (hg.valid.locOK_at hz).tgt z rfl hz ht
  rcases hc.2 with h | ⟨h0, -⟩
  · exact h
  · exact absurd (fun c h => h0 c ((hg.valid.harc_of_tgt ht).1 h)) hl

/-- The first target below an active position. -/
lemma exists_tau {c : Pos V} (hc : χ.act c) :
    ∃ z, χ.act z ∧ z.IsTgt ∧ ReflTransGen χ.harc c z ∧ χ.cl HT z = χ.cl HT c ∧ χ.PortsFrom c z ∧
      ∀ x i, LabRel χ.harc χ.encH c (χ.hat HT x) i ↔ LabRel χ.harc χ.encH z (χ.hat HT x) i := by
  classical
  suffices key : ∀ n, ∀ c, χ.act c →
      ((Pos.all HT p).filter fun y => ReflTransGen χ.harc c y).card = n →
      ∃ z, χ.act z ∧ z.IsTgt ∧ ReflTransGen χ.harc c z ∧ χ.cl HT z = χ.cl HT c ∧
        χ.PortsFrom c z ∧ ∀ x i, LabRel χ.harc χ.encH c (χ.hat HT x) i ↔
          LabRel χ.harc χ.encH z (χ.hat HT x) i from key _ c hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn
  rcases Pos.isPort_or_isTgt c with hp | ht
  · obtain ⟨c₁, hc₁⟩ := hg.valid.port_has_out hp hc
    have hc₁a := (hg.valid.harc_act hc₁).2
    have hsub : ((Pos.all HT p).filter fun y => ReflTransGen χ.harc c₁ y) ⊂
        ((Pos.all HT p).filter fun y => ReflTransGen χ.harc c y) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩
      · intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨hy.1, ReflTransGen.head hc₁ hy.2⟩
      · have hcm : c ∈ (Pos.all HT p).filter fun y => ReflTransGen χ.harc c y :=
          mem_filter.2 ⟨(Pos.mem_all HT).2 (hg.valid.valid_of_act hc), ReflTransGen.refl⟩
        rw [← e, mem_filter] at hcm
        have h1 := RTree.anc_depth (R := hg.tree) hcm.2
        have h2 := hg.tree.depth_arc hc₁
        simp only [tree] at h1 h2
        omega
    obtain ⟨z, hza, hzt, hcz, hcl, hpf, hlab⟩ := ih _ (hn ▸ card_lt_card hsub) c₁ hc₁a rfl
    -- every descendant of `c` other than `c` is a descendant of `c₁`
    have hdesc : ∀ y, ReflTransGen χ.harc c y → y ≠ c → ReflTransGen χ.harc c₁ y := by
      intro y hy hne
      obtain ⟨c', hc', hc'y⟩ := hg.not_leaf_of_anc hT hy (Ne.symm hne)
      rwa [hg.valid.port_out_unique hp hc' hc₁] at hc'y
    refine ⟨z, hza, hzt, ReflTransGen.head hc₁ hcz, ?_, ?_, ?_⟩
    · rw [hcl]
      apply subset_antisymm
      · exact hg.cl_mono hT (ReflTransGen.single hc₁)
      · intro x hx
        rw [mem_cl] at hx ⊢
        exact hdesc _ hx (fun e => Pos.not_isPort_of_isTgt (hg.hat_tgt hT x) (e ▸ hp))
    · intro w hcw hwz hwne
      by_cases hwc : w = c
      · rw [hwc]; exact hp
      · exact hpf w (hdesc w hcw hwc) hwz hwne
    · intro x i
      rw [← hlab x i]
      constructor
      · intro h
        cases h with
        | base hl => exact absurd hc₁ (hl c₁)
        | @step _ c' _ i' hcc' h' =>
          rw [hg.valid.port_out_unique hp hcc' hc₁] at h'
          simpa [encH, hp] using h'
      · intro h
        have := LabRel.step (E := χ.encH) hc₁ h
        simpa [encH, hp] using this
  · refine ⟨c, hc, ht, ReflTransGen.refl, rfl, ?_, fun _ _ => Iff.rfl⟩
    intro w hcw hwc hne
    exact absurd (RTree.anc_eq_of_depth (R := hg.tree) hcw (RTree.anc_depth (R := hg.tree) hwc))
      (Ne.symm hne)

/-- Two first targets below the same position coincide. -/
lemma tau_unique {y z z' : Pos V} (hz : ReflTransGen χ.harc y z) (hz' : ReflTransGen χ.harc y z')
    (ht : z.IsTgt) (ht' : z'.IsTgt) (hp : χ.PortsFrom y z) (hp' : χ.PortsFrom y z') :
    z = z' := by
  induction hz using ReflTransGen.head_induction_on with
  | refl =>
    by_contra hne
    exact Pos.not_isPort_of_isTgt ht (hp' _ ReflTransGen.refl hz' hne)
  | @head y y₁ hyy₁ hy₁z ih =>
    have hyz : y ≠ z := by
      intro e
      subst e
      have := hg.tree.depth_arc hyy₁
      have := RTree.anc_depth (R := hg.tree) hy₁z
      simp only [tree] at *
      omega
    have hyp : y.IsPort := hp y ReflTransGen.refl (ReflTransGen.head hyy₁ hy₁z) hyz
    have hyz' : y ≠ z' := fun e => Pos.not_isPort_of_isTgt ht' (e ▸ hyp)
    obtain ⟨y₁', hy₁', hy₁'z'⟩ := hg.not_leaf_of_anc hT hz' hyz'
    rw [hg.valid.port_out_unique hyp hy₁' hyy₁] at hy₁'z'
    exact ih hy₁'z' (fun w hw hwz hne => hp w (ReflTransGen.head hyy₁ hw) hwz hne)
      (fun w hw hwz hne => hp' w (ReflTransGen.head hyy₁ hw) hwz hne)

/-- Labels pass unchanged through ports. -/
lemma labRel_portsFrom {a z : Pos V} (haz : ReflTransGen χ.harc a z) (hpf : χ.PortsFrom a z)
    (x : Pos V) (i : Fin b) :
    LabRel χ.harc χ.encH a x i ↔ LabRel χ.harc χ.encH z x i := by
  induction haz using ReflTransGen.head_induction_on generalizing i with
  | refl => exact Iff.rfl
  | @head a a₁ haa₁ ha₁z ih =>
    have haz : a ≠ z := by
      intro e
      subst e
      have := hg.tree.depth_arc haa₁
      have := RTree.anc_depth (R := hg.tree) ha₁z
      simp only [tree] at *
      omega
    have hap : a.IsPort := hpf a ReflTransGen.refl (ReflTransGen.head haa₁ ha₁z) haz
    rw [← ih (fun w hw hwz hne => hpf w (ReflTransGen.head haa₁ hw) hwz hne)]
    constructor
    · intro h
      obtain ⟨c', i', hac', hc', rfl⟩ := RTree.labRel_inv h (fun hl => hl a₁ haa₁)
      rw [hg.valid.port_out_unique hap hac' haa₁] at hc'
      simpa [encH, hap] using hc'
    · intro h
      have := LabRel.step (E := χ.encH) haa₁ h
      simpa [encH, hap] using this

lemma labRel_anc' {c : Pos V} {x : Pos V} {i : Fin b}
    (h : LabRel χ.harc χ.encH c x i) : ReflTransGen χ.harc c x :=
  RTree.labRel_anc (R := hg.tree) h

/-- `cl` is injective on the active targets. -/
lemma cl_inj {z z' : Pos V} (hz : χ.act z) (ht : z.IsTgt) (hz' : χ.act z') (ht' : z'.IsTgt)
    (h : χ.cl HT z = χ.cl HT z') : z = z' := by
  have key : ∀ z z', χ.act z → z.IsTgt → χ.act z' → χ.cl HT z = χ.cl HT z' →
      ReflTransGen χ.harc z z' → z = z' := by
    intro z z' hz ht hz' h hzz'
    by_contra hne
    obtain ⟨c, hc, hcz'⟩ := hg.not_leaf_of_anc hT hzz' hne
    have hnl : ¬ IsLeafOf χ.harc z := fun hl => hl c hc
    obtain ⟨cL, cR, hLR, hL, hR, -, -, -⟩ := hg.out2 hT hz ht hnl
    have hd : ∃ d, χ.harc z d ∧ d ≠ c := by
      by_cases hcL : c = cL
      · exact ⟨cR, (hg.valid.harc_of_tgt ht).2 hR, fun e => hLR (hcL ▸ e.symm)⟩
      · exact ⟨cL, (hg.valid.harc_of_tgt ht).2 hL, fun e => hcL e.symm⟩
    obtain ⟨d, hzd, hdc⟩ := hd
    obtain ⟨y, hy⟩ := hg.exists_hat_below hT (hg.valid.harc_act hzd).2
    have hyz : y ∈ χ.cl HT z' := by
      rw [← h, mem_cl]; exact ReflTransGen.head hzd hy
    rw [mem_cl] at hyz
    exact hdc (RTree.sibling (R := hg.tree) hzd hc hy (hcz'.trans hyz))
  obtain ⟨x, hx⟩ := hg.cl_nonempty hT hz
  have hx' : x ∈ χ.cl HT z' := h ▸ hx
  rcases hg.anc_of_cl hT hx hx' with h1 | h1
  · exact key z z' hz ht hz' h h1
  · exact (key z' z hz' ht' hz h.symm h1).symm

/-- A leaf target is some `x̂`, and its set of leaves is `{x}`. -/
lemma cl_leaf {z : Pos V} (hz : χ.act z) (hl : IsLeafOf χ.harc z) : ∃ x, χ.cl HT z = {x} := by
  obtain ⟨x, rfl⟩ := hg.leaf_eq_hat hT hz hl
  exact ⟨x, hg.cl_hat hT x⟩

/-- The two children of a binary target split its leaves. -/
lemma cl_split {z cL cR : Pos V} (_hz : χ.act z) (ht : z.IsTgt) (hLR : cL ≠ cR)
    (hL : χ.loc z cL) (hR : χ.loc z cR) (hall : ∀ c, χ.loc z c → c = cL ∨ c = cR) :
    Disjoint (χ.cl HT cL) (χ.cl HT cR) ∧ χ.cl HT cL ∪ χ.cl HT cR = χ.cl HT z := by
  have hzL := (hg.valid.harc_of_tgt ht).2 hL
  have hzR := (hg.valid.harc_of_tgt ht).2 hR
  refine ⟨disjoint_left.2 fun x h1 h2 => hLR (RTree.sibling (R := hg.tree) hzL hzR
    (mem_cl.1 h1) (mem_cl.1 h2)), subset_antisymm (union_subset (hg.cl_mono hT
      (ReflTransGen.single hzL)) (hg.cl_mono hT (ReflTransGen.single hzR))) ?_⟩
  intro x hx
  have hzx := mem_cl.1 hx
  have hne : z ≠ χ.hat HT x := fun e => (e ▸ hg.hat_leaf hT x) cL hzL
  obtain ⟨c, hc, hcx⟩ := hg.not_leaf_of_anc hT hzx hne
  rcases hall c ((hg.valid.harc_of_tgt ht).1 hc) with rfl | rfl
  · exact mem_union_left _ (mem_cl.2 hcx)
  · exact mem_union_right _ (mem_cl.2 hcx)

/-! ### The represented layout -/

end Good

/-- The clusters of the layout represented by `χ`. -/
noncomputable def clusters (χ : Config V b) (HT : Finset (Finset V)) (p : ℕ) :
    Finset (Finset V) := (χ.tgts HT p).image (χ.cl HT)

open Classical in
/-- The target position representing a cluster. -/
noncomputable def tgtOf (χ : Config V b) (HT : Finset (Finset V)) (u : Finset V) : Pos V :=
  if h : ∃ z, χ.act z ∧ z.IsTgt ∧ χ.cl HT z = u then h.choose else .tgt u 0

namespace Good

variable {ρ : Pos V} (hg : χ.Good HT p ρ) (hT : IsHier univ HT)
include hg hT

lemma mem_clusters {u : Finset V} :
    u ∈ χ.clusters HT p ↔ ∃ z, χ.act z ∧ z.IsTgt ∧ χ.cl HT z = u := by
  unfold clusters
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ((hg.mem_tgts hT).1 hz).1, ((hg.mem_tgts hT).1 hz).2, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩
    exact ⟨z, (hg.mem_tgts hT).2 ⟨h1, h2⟩, rfl⟩

lemma tgtOf_spec {u : Finset V} (hu : u ∈ χ.clusters HT p) :
    χ.act (χ.tgtOf HT u) ∧ (χ.tgtOf HT u).IsTgt ∧ χ.cl HT (χ.tgtOf HT u) = u := by
  have h := (hg.mem_clusters hT).1 hu
  unfold tgtOf
  rw [dite_eq_left h]
  exact h.choose_spec

lemma tgtOf_cl {z : Pos V} (hz : χ.act z) (ht : z.IsTgt) : χ.tgtOf HT (χ.cl HT z) = z := by
  have hu : χ.cl HT z ∈ χ.clusters HT p := (hg.mem_clusters hT).2 ⟨z, hz, ht, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hg.tgtOf_spec hT hu
  exact hg.cl_inj hT h1 h2 hz ht h3

lemma isHier : IsHier univ (χ.clusters HT p) where
  top_mem := (hg.mem_clusters hT).2 ⟨ρ, hg.root.1, hg.root.2.1, hg.cl_root hT⟩
  subset_top := fun _ _ => subset_univ _
  singleton_mem := fun x _ => (hg.mem_clusters hT).2
    ⟨_, hg.hat_act hT x, hg.hat_tgt hT x, hg.cl_hat hT x⟩
  nonempty := by
    intro L hL
    obtain ⟨z, hz, -, rfl⟩ := (hg.mem_clusters hT).1 hL
    exact hg.cl_nonempty hT hz
  laminar := by
    intro L hL M hM
    obtain ⟨z, hz, -, rfl⟩ := (hg.mem_clusters hT).1 hL
    obtain ⟨z', hz', -, rfl⟩ := (hg.mem_clusters hT).1 hM
    by_cases hd : Disjoint (χ.cl HT z) (χ.cl HT z')
    · exact Or.inr (Or.inr hd)
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
      rcases hg.anc_of_cl hT hx hx' with h | h
      · exact Or.inr (Or.inl (hg.cl_mono hT h))
      · exact Or.inl (hg.cl_mono hT h)
  binary := by
    intro L hL hc
    obtain ⟨z, hz, ht, rfl⟩ := (hg.mem_clusters hT).1 hL
    have hnl : ¬ IsLeafOf χ.harc z := by
      intro hl
      obtain ⟨x, hx⟩ := hg.cl_leaf hT hz hl
      rw [hx, card_singleton] at hc
      omega
    obtain ⟨cL, cR, hLR, hL', hR', hall, -, -⟩ := hg.out2 hT hz ht hnl
    obtain ⟨hd, hu⟩ := hg.cl_split hT hz ht hLR hL' hR' hall
    have hLa := (hg.valid.loc_spec hL').2.1
    have hRa := (hg.valid.loc_spec hR').2.1
    obtain ⟨zL, hzL, hzLt, -, hclL, -⟩ := hg.exists_tau hT hLa
    obtain ⟨zR, hzR, hzRt, -, hclR, -⟩ := hg.exists_tau hT hRa
    refine ⟨χ.cl HT cL, (hg.mem_clusters hT).2 ⟨zL, hzL, hzLt, hclL⟩, χ.cl HT cR,
      (hg.mem_clusters hT).2 ⟨zR, hzR, hzRt, hclR⟩, hd, hu⟩

/-- The layout represented by `χ`. -/
noncomputable def layout : Layout V := ⟨χ.clusters HT p, hg.isHier hT⟩

/-- The placement: each node of `U` is placed at the node of `T` hosting its target position. -/
lemma isPlacement :
    IsPlacement HT (χ.clusters HT p) fun u => (χ.tgtOf HT u).host HT := by
  refine ⟨fun u hu => hg.valid.act_host _ (hg.tgtOf_spec hT hu).1, fun x => ?_⟩
  have := hg.tgtOf_cl hT (hg.hat_act hT x) (hg.hat_tgt hT x)
  rw [hg.cl_hat hT x] at this
  show (χ.tgtOf HT {x}).host HT = {x}
  rw [this]
  exact (hg.hat_spec hT x).1

/-- The target of the parent of a non-root node of `U` is the nearest target above its target,
and only ports lie strictly between them. -/
lemma tgtOf_par {u : Finset V} (hu : u ∈ χ.clusters HT p) (hne : u ≠ univ) :
    ReflTransGen χ.harc (χ.tgtOf HT (IsHier.par (χ.clusters HT p) u)) (χ.tgtOf HT u) ∧
    χ.tgtOf HT (IsHier.par (χ.clusters HT p) u) ≠ χ.tgtOf HT u ∧
    ∀ w, ReflTransGen χ.harc (χ.tgtOf HT (IsHier.par (χ.clusters HT p) u)) w →
      ReflTransGen χ.harc w (χ.tgtOf HT u) →
      w ≠ χ.tgtOf HT (IsHier.par (χ.clusters HT p) u) → w ≠ χ.tgtOf HT u → w.IsPort := by
  classical
  obtain ⟨hza, hzt, hzu⟩ := hg.tgtOf_spec hT hu
  set z := χ.tgtOf HT u with hzdef
  set TA := (χ.tgts HT p).filter fun y => ReflTransGen χ.harc y z ∧ y ≠ z with hTA
  have hρz : ρ ≠ z := by
    intro e
    apply hne
    rw [← hzu, ← e, hg.cl_root hT]
  have hρTA : ρ ∈ TA := mem_filter.2 ⟨(hg.mem_tgts hT).2 ⟨hg.root.1, hg.root.2.1⟩,
    hg.root_anc hza, hρz⟩
  obtain ⟨z', hz'TA, hmax⟩ := exists_max_image TA hg.tree.depth ⟨ρ, hρTA⟩
  obtain ⟨hz'tg, hz'z, hz'ne⟩ := mem_filter.1 hz'TA
  obtain ⟨hz'a, hz't⟩ := (hg.mem_tgts hT).1 hz'tg
  -- only ports strictly between `z'` and `z`
  have hports : ∀ w, ReflTransGen χ.harc z' w → ReflTransGen χ.harc w z → w ≠ z' → w ≠ z →
      w.IsPort := by
    intro w h1 h2 hw1 hw2
    rcases Pos.isPort_or_isTgt w with hp | htw
    · exact hp
    · exfalso
      have hwa := hg.anc_act h1 hz'a
      have hwTA : w ∈ TA := mem_filter.2 ⟨(hg.mem_tgts hT).2 ⟨hwa, htw⟩, h2, hw2⟩
      have := hmax w hwTA
      have := hg.anc_ne_depth hT h1 (Ne.symm hw1)
      omega
  -- `cl z'` is the parent of `u`
  have hpar : IsHier.par (χ.clusters HT p) u = χ.cl HT z' := by
    apply (hg.isHier hT).par_eq_of ((hg.mem_clusters hT).2 ⟨z', hz'a, hz't, rfl⟩)
    · rw [← hzu]
      refine Finset.ssubset_iff_subset_ne.2 ⟨hg.cl_mono hT hz'z, fun e => hz'ne ?_⟩
      exact hg.cl_inj hT hz'a hz't hza hzt e.symm
    · intro M hM huM
      obtain ⟨z'', hz''a, hz''t, rfl⟩ := (hg.mem_clusters hT).1 hM
      obtain ⟨x, hx⟩ := hg.cl_nonempty hT hza
      have hx' : x ∈ χ.cl HT z'' := huM.1 (hzu ▸ hx)
      rcases hg.anc_of_cl hT hx hx' with h1 | h1
      · exfalso
        have := hg.cl_mono hT h1
        rw [hzu] at this
        exact huM.2 this
      · have hz''ne : z'' ≠ z := by
          intro e
          rw [e, hzu] at huM
          exact huM.2 subset_rfl
        have hz''TA : z'' ∈ TA := mem_filter.2 ⟨(hg.mem_tgts hT).2 ⟨hz''a, hz''t⟩, h1, hz''ne⟩
        have hd := hmax z'' hz''TA
        rcases RTree.anc_total (R := hg.tree) hz'z h1 with h2 | h2
        · have := RTree.anc_eq_of_depth (R := hg.tree) h2 hd
          rw [this]
        · exact hg.cl_mono hT h2
  rw [hpar, hg.tgtOf_cl hT hz'a hz't]
  exact ⟨hz'z, hz'ne, hports⟩

/-- A walk between positions on different sides of the edge above `t` crosses it. -/
lemma crossing {a z : Pos V} (h : ReflTransGen χ.harc a z) {t : Finset V}
    (hside : ¬ (a.host HT ⊆ t ↔ z.host HT ⊆ t)) :
    ∃ y y', ReflTransGen χ.harc a y ∧ χ.harc y y' ∧ ReflTransGen χ.harc y' z ∧
      ¬ (y.host HT ⊆ t ↔ y'.host HT ⊆ t) := by
  induction h with
  | refl => exact absurd Iff.rfl hside
  | @tail w z haw hwz ih =>
    by_cases hw : w.host HT ⊆ t ↔ z.host HT ⊆ t
    · obtain ⟨y, y', h1, h2, h3, h4⟩ := ih (fun h' => hside (h'.trans hw))
      exact ⟨y, y', h1, h2, h3.tail hwz, h4⟩
    · exact ⟨w, z, haw, hwz, ReflTransGen.refl, hw⟩

/-- An arc crossing the edge above `t` joins the ports `lo t i` and `up t i`. -/
lemma cross_ports {y y' : Pos V} (h : χ.harc y y') {t : Finset V} (ht : t ∈ HT)
    (hside : ¬ (y.host HT ⊆ t ↔ y'.host HT ⊆ t)) :
    ∃ i, i < p ∧ ((y = .lo t i ∧ y' = .up t i) ∨ (y = .up t i ∧ y' = .lo t i)) := by
  rcases hg.valid.harc_host h with he | ⟨hp, rfl⟩
  · rw [he] at hside; exact absurd Iff.rfl hside
  · have hya := (hg.valid.harc_act h).1
    have hvalid := hg.valid.valid_of_act hya
    -- the lower node of the crossed edge is `t`
    have key : ∀ s, s ∈ HT → s ≠ univ → ¬ (s ⊆ t ↔ IsHier.par HT s ⊆ t) → s = t := by
      intro s hs hsu hst
      have hsp := hT.ssubset_par hs hsu
      by_contra hne
      have h1 : s ⊆ t := by
        by_contra h1
        exact hst ⟨fun h => absurd h h1, fun h => absurd (hsp.1.trans h) h1⟩
      have h2 : s ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨h1, hne⟩
      exact hst ⟨fun _ => par_subset_of_ssubset ht h2, fun _ => h1⟩
    cases y with
    | tgt s i => exact absurd hp id
    | lo s i =>
      obtain ⟨hs, hsu, hi⟩ := hvalid
      have := key s hs hsu hside
      subst this
      exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    | up s i =>
      obtain ⟨hs, hsu, hi⟩ := hvalid
      have := key s hs hsu (fun h' => hside h'.symm)
      subst this
      exact ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩

/-- **Claim 6.4 (`⇒`), congestion.** The placement has congestion at most `p` on every edge. -/
lemma congestion_le {t : Finset V} (ht : t ∈ HT) :
    congestion (χ.clusters HT p) (fun u => (χ.tgtOf HT u).host HT) t ≤ p := by
  classical
  set U := χ.clusters HT p
  set S := (U.erase univ).filter fun u =>
    ¬ ((χ.tgtOf HT u).host HT ⊆ t ↔ (χ.tgtOf HT (IsHier.par U u)).host HT ⊆ t)
  -- the port `lo t i` used by the crossing route
  have hex : ∀ u ∈ S, ∃ i, i < p ∧ ReflTransGen χ.harc (.lo t i) (χ.tgtOf HT u) ∧
      χ.PortsFrom (.lo t i) (χ.tgtOf HT u) := by
    intro u huS
    obtain ⟨hue, hside⟩ := mem_filter.1 huS
    obtain ⟨hune, huU⟩ := mem_erase.1 hue
    obtain ⟨h1, h2, h3⟩ := hg.tgtOf_par hT huU hune
    obtain ⟨y, y', hay, hyy', hy'z, hcross⟩ := hg.crossing hT h1 (fun h' => hside h'.symm)
    obtain ⟨i, hi, hyi⟩ := hg.cross_ports hT hyy' ht hcross
    have hlo : ReflTransGen χ.harc (χ.tgtOf HT (IsHier.par U u)) (.lo t i) ∧
        ReflTransGen χ.harc (.lo t i) (χ.tgtOf HT u) := by
      rcases hyi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hay, ReflTransGen.head hyy' hy'z⟩
      · exact ⟨hay.tail hyy', hy'z⟩
    refine ⟨i, hi, hlo.2, fun w hw hwz hwne => h3 w (hlo.1.trans hw) hwz ?_ hwne⟩
    intro e
    have hpar_a := (hg.tgtOf_spec hT ((hg.isHier hT).par_spec huU hune).1).2.1
    rw [← e] at hpar_a
    have := RTree.anc_eq_of_depth (R := hg.tree) hw
      (RTree.anc_depth (R := hg.tree) (hlo.1.trans (ReflTransGen.refl)) |> fun _ =>
        RTree.anc_depth (R := hg.tree) (e ▸ hlo.1))
    rw [← this] at hpar_a
    exact Pos.not_isPort_of_isTgt hpar_a trivial
  choose! f hf using hex
  have hmaps : Set.MapsTo f S (range p) := fun u hu => mem_range.2 (hf u hu).1
  have hinj : Set.InjOn f S := by
    intro u hu u' hu' he
    have hu1 := (hf u hu)
    have hu2 := (hf u' hu')
    rw [he] at hu1
    have hz := hg.tau_unique hT hu1.2.1 hu2.2.1
      (hg.tgtOf_spec hT (mem_erase.1 (mem_filter.1 hu).1).2).2.1
      (hg.tgtOf_spec hT (mem_erase.1 (mem_filter.1 hu').1).2).2.1 hu1.2.2 hu2.2.2
    rw [← (hg.tgtOf_spec hT (mem_erase.1 (mem_filter.1 hu).1).2).2.2,
      ← (hg.tgtOf_spec hT (mem_erase.1 (mem_filter.1 hu').1).2).2.2, hz]
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_range] at this
  exact this

/-- **Claim 6.4 (`⇒`).** The represented layout satisfies all the separation bounds. -/
theorem sepCost_le : ∀ X ∈ HT, sepCost (hg.layout hT) X ≤ p :=
  sepCost_le_of_placement ⟨HT, hT⟩ (hg.layout hT) (hg.isPlacement hT)
    (fun _t ht _ => hg.congestion_le hT ht)

end Good

/-- The encoding on `H` defines `G` under the identification `x̂ = x`. -/
def DefinesG (χ : Config V b) (HT : Finset (Finset V)) (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ∀ e, AdjVal χ.harc χ.encH (χ.hat HT x) (χ.hat HT y) e → (G.Adj x y ↔ e = true)

open Classical in
/-- The left child of a node of the represented layout. -/
noncomputable def leftOf (χ : Config V b) (HT : Finset (Finset V)) (u : Finset V) : Finset V :=
  if h : χ.Out2 (χ.tgtOf HT u) then χ.cl HT h.choose else ∅

open Classical in
/-- The label of `x` at a node of the represented layout. -/
noncomputable def labOf (χ : Config V b) (HT : Finset (Finset V)) (hb : 0 < b) (u : Finset V)
    (x : V) : Fin b :=
  if h : ∃ i, LabRel χ.harc χ.encH (χ.tgtOf HT u) (χ.hat HT x) i then h.choose else ⟨0, hb⟩

open Classical in
/-- The maps at a node of the represented layout. -/
noncomputable def φOf (χ : Config V b) (HT : Finset (Finset V)) (u : Finset V) (l : Bool) :
    Fin b → Fin b :=
  if h : χ.Out2 (χ.tgtOf HT u) then
    χ.φ (χ.tgtOf HT u) (if l then h.choose else h.choose_spec.choose) else id

namespace Good

variable {ρ : Pos V} (hg : χ.Good HT p ρ) (hT : IsHier univ HT)
include hg hT

/-- The data of a binary node of the represented layout. -/
lemma node_data {u : Finset V} (hu : u ∈ χ.clusters HT p) (hc : 1 < u.card) :
    ∃ cL cR, cL ≠ cR ∧ χ.loc (χ.tgtOf HT u) cL ∧ χ.loc (χ.tgtOf HT u) cR ∧
      (∀ c, χ.loc (χ.tgtOf HT u) c → c = cL ∨ c = cR) ∧ χ.isLeft (χ.tgtOf HT u) cL ∧
      ¬ χ.isLeft (χ.tgtOf HT u) cR ∧ χ.leftOf HT u = χ.cl HT cL ∧
      (∀ l, χ.φOf HT u l = χ.φ (χ.tgtOf HT u) (if l then cL else cR)) ∧
      Disjoint (χ.cl HT cL) (χ.cl HT cR) ∧ χ.cl HT cL ∪ χ.cl HT cR = u ∧
      χ.cl HT cL ∈ χ.clusters HT p ∧ χ.cl HT cR ∈ χ.clusters HT p := by
  obtain ⟨hza, hzt, hzu⟩ := hg.tgtOf_spec hT hu
  have hnl : ¬ IsLeafOf χ.harc (χ.tgtOf HT u) := by
    intro hl
    obtain ⟨x, hx⟩ := hg.cl_leaf hT hza hl
    rw [hzu] at hx
    rw [hx, card_singleton] at hc
    omega
  have h2 := hg.out2 hT hza hzt hnl
  obtain ⟨hLR, hL, hR, hall, hl1, hl2⟩ := h2.choose_spec.choose_spec
  obtain ⟨hd, hun⟩ := hg.cl_split hT hza hzt hLR hL hR hall
  have hLa := (hg.valid.loc_spec hL).2.1
  have hRa := (hg.valid.loc_spec hR).2.1
  obtain ⟨zL, hzL, hzLt, -, hclL, -⟩ := hg.exists_tau hT hLa
  obtain ⟨zR, hzR, hzRt, -, hclR, -⟩ := hg.exists_tau hT hRa
  refine ⟨h2.choose, h2.choose_spec.choose, hLR, hL, hR, hall, hl1, hl2, ?_, ?_, hd, ?_,
    (hg.mem_clusters hT).2 ⟨zL, hzL, hzLt, hclL⟩, (hg.mem_clusters hT).2 ⟨zR, hzR, hzRt, hclR⟩⟩
  · unfold leftOf; rw [dite_eq_left h2]
  · intro l; unfold φOf; rw [dite_eq_left h2]
  · rw [hun, hzu]

lemma orderedChildren : OrderedChildren (χ.clusters HT p) (χ.leftOf HT) := by
  intro u hu hc
  obtain ⟨cL, cR, hLR, hL, hR, -, -, -, hleft, -, hd, hun, hLm, hRm⟩ := hg.node_data hT hu hc
  have hsd : u \ χ.leftOf HT u = χ.cl HT cR := by
    rw [hleft, ← hun, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
    exact hd.symm
  rw [hsd, hleft]
  exact ⟨hLm, hRm, hun ▸ subset_union_left, hg.cl_nonempty hT (hg.valid.loc_spec hL).2.1,
    hg.cl_nonempty hT (hg.valid.loc_spec hR).2.1⟩

lemma labOf_spec (hb : 0 < b) {u : Finset V} (hu : u ∈ χ.clusters HT p) {x : V} (hx : x ∈ u) :
    LabRel χ.harc χ.encH (χ.tgtOf HT u) (χ.hat HT x) (χ.labOf HT hb u x) := by
  obtain ⟨-, -, hzu⟩ := hg.tgtOf_spec hT hu
  have hex : ∃ i, LabRel χ.harc χ.encH (χ.tgtOf HT u) (χ.hat HT x) i :=
    RTree.labRel_exists (R := hg.tree) (mem_cl.1 (by rw [hzu]; exact hx)) (hg.hat_leaf hT x)
  unfold labOf
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Labels at a child position agree with those at the first target below it. -/
lemma labRel_child (hb : 0 < b) {c : Pos V} (hc : χ.act c) (hcl : χ.cl HT c ∈ χ.clusters HT p)
    {x : V} (hx : x ∈ χ.cl HT c) :
    LabRel χ.harc χ.encH c (χ.hat HT x) (χ.labOf HT hb (χ.cl HT c) x) := by
  obtain ⟨z, hza, hzt, -, hclz, -, hlab⟩ := hg.exists_tau hT hc
  have := hg.labOf_spec hT hb hcl hx
  rw [← hclz, hg.tgtOf_cl hT hza hzt] at this
  rw [hlab, ← hclz]
  exact this

/-- The class encoding of `G` on the represented layout. -/
noncomputable def classEnc (hb : 0 < b) (G : SimpleGraph V) (hdef : χ.DefinesG HT G) :
    ClassEnc G (χ.clusters HT p) (χ.leftOf HT) b where
  lab := χ.labOf HT hb
  φ := χ.φOf HT
  M u := χ.M (χ.tgtOf HT u)
  cons := by
    intro t ht hc x hx
    obtain ⟨cL, cR, hLR, hL, hR, hall, -, -, hleft, hφ, hd, hun, hLm, hRm⟩ := hg.node_data hT ht hc
    obtain ⟨hza, hzt, hzu⟩ := hg.tgtOf_spec hT ht
    have hzL := (hg.valid.harc_of_tgt hzt).2 hL
    have hzR := (hg.valid.harc_of_tgt hzt).2 hR
    have hsd : t \ χ.leftOf HT t = χ.cl HT cR := by
      rw [hleft, ← hun, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
      exact hd.symm
    have hlab := hg.labOf_spec hT hb ht hx
    obtain ⟨c', i', hzc', hc', hi'⟩ := RTree.labRel_inv hlab (fun hl => hl cL hzL)
    rw [hi']
    · have hφz : χ.encH.φ (χ.tgtOf HT t) c' = χ.φ (χ.tgtOf HT t) c' := by
        simp [encH, Pos.not_isPort_of_isTgt hzt]
      rcases hall c' ((hg.valid.harc_of_tgt hzt).1 hzc') with rfl | rfl
      · have hxL : x ∈ χ.cl HT c' := mem_cl.2 (labRel_anc' hg hT hc')
        have hch : childOf (χ.leftOf HT) t x = χ.cl HT c' := by
          unfold childOf; rw [ite_eq_left (hleft ▸ hxL), hleft]
        rw [hch, hφ, hφz]
        simp only [hleft, hxL, decide_true, ite_true]
        rw [RTree.labRel_unique (R := hg.tree) hc' (hg.labRel_child hT hb
          (hg.valid.loc_spec hL).2.1 hLm hxL)]
      · have hxR : x ∈ χ.cl HT c' := mem_cl.2 (labRel_anc' hg hT hc')
        have hxL : x ∉ χ.cl HT cL := disjoint_right.1 hd hxR
        have hch : childOf (χ.leftOf HT) t x = χ.cl HT c' := by
          unfold childOf; rw [ite_eq_right (hleft ▸ hxL), hsd]
        rw [hch, hφ, hφz]
        simp only [hleft, hxL, decide_false, Bool.false_eq_true, ite_false]
        rw [RTree.labRel_unique (R := hg.tree) hc' (hg.labRel_child hT hb
          (hg.valid.loc_spec hR).2.1 hRm hxR)]
  edges := by
    intro t ht hc x hx y hy
    obtain ⟨cL, cR, hLR, hL, hR, -, hl1, hl2, hleft, -, hd, hun, hLm, hRm⟩ := hg.node_data hT ht hc
    obtain ⟨hza, hzt, -⟩ := hg.tgtOf_spec hT ht
    have hsd : t \ χ.leftOf HT t = χ.cl HT cR := by
      rw [hleft, ← hun, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
      exact hd.symm
    rw [hsd] at hy ⊢
    rw [hleft] at hx ⊢
    have hxy : x ≠ y := fun e => disjoint_left.1 hd hx (e ▸ hy)
    apply hdef x y hxy
    refine ⟨χ.tgtOf HT t, cL, cR, _, _, (hg.valid.harc_of_tgt hzt).2 hL,
      (hg.valid.harc_of_tgt hzt).2 hR, hl1, hl2, rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact hg.labRel_child hT hb (hg.valid.loc_spec hL).2.1 hLm hx
    · exact hg.labRel_child hT hb (hg.valid.loc_spec hR).2.1 hRm hy

/-- **The width bound.** If the encoding on `H` defines `G`, the represented layout has width at
most `b` (Lemma 6.2). -/
theorem width_le (hb : 0 < b) (G : SimpleGraph V) [DecidableRel G.Adj] (hdef : χ.DefinesG HT G) :
    (hg.layout hT).width G ≤ b := by
  have h := (width_le_iff_classEnc (G := G) (hg.isHier hT) (hg.orderedChildren hT) hb).2
    ⟨hg.classEnc hT hb G hdef⟩
  exact Finset.sup_le h

end Good

end Config

end CwApprox
