import CwApprox.DPBase

/-!
# Clean choices

A configuration is *clean* if it carries no data outside the valid positions: arc directions,
child orders, maps, tables and labels are trivial at the positions that do not exist, and child
orders and maps only concern pairs of valid positions at one node (`Clean`).  The states of the
dynamic programming are built from clean choices, so that a state is determined by finitely many
data (`DPCount.lean`).

Cleaning a good configuration (`cleanCfg`) changes neither the port graph `H` nor the
comparison graphs (`cleanCfg_good`, `cleanCfg_cmp`): the comparison graphs only read the
encoding at nodes with children and at the target leaves (`Carc.congr_enc`).
-/

open Finset

namespace CwApprox

/-- The comparison graph only reads the second encoding at nodes with children (the maps along
arcs, and the child order and table at nodes with two children) and at the images of the
leaves. -/
lemma Carc.congr_enc {N₁ N₂ Λ₁ Λ₂ : Type*} {arc₁ : N₁ → N₁ → Prop} {E₁ : Enc N₁ Λ₁}
    {arc₂ : N₂ → N₂ → Prop} {E₂ E₂' : Enc N₂ Λ₂} {Lf : N₁ → Prop} {hat : N₁ → N₂} {e : Bool}
    (hφ : ∀ a u c, arc₂ a u → arc₂ u c → E₂.φ u c = E₂'.φ u c)
    (hl : ∀ u cL cR, arc₂ u cL → arc₂ u cR → cL ≠ cR →
      (E₂.left u cL ↔ E₂'.left u cL) ∧ (E₂.left u cR ↔ E₂'.left u cR) ∧ E₂.M u = E₂'.M u)
    (hlab : ∀ x, Lf x → E₂.lab (hat x) = E₂'.lab (hat x))
    {ω ω' : (N₁ × N₁ × Λ₁ × Bool) ⊕ (N₂ × N₂ × Λ₂ × Bool)} {j : ℕ}
    (h : Carc arc₁ E₁ arc₂ E₂ Lf hat e ω ω' j) : Carc arc₁ E₁ arc₂ E₂' Lf hat e ω ω' j := by
  cases h with
  | inT hq => exact Carc.inT hq
  | inH hr =>
    cases hr with
    | up1 h => exact Carc.inH (Qarc.up1 h)
    | dn1 h => exact Carc.inH (Qarc.dn1 h)
    | @up2 a u c i h1 h2 =>
      rw [hφ a u c h1 h2]
      exact Carc.inH (Qarc.up2 h1 h2)
    | @dn2 a u c i h1 h2 =>
      rw [hφ a u c h1 h2]
      exact Carc.inH (Qarc.dn2 h1 h2)
    | @tL u cL cR i j h1 h2 h3 h4 h5 =>
      have hne : cL ≠ cR := fun e => h4 (e ▸ h3)
      obtain ⟨k1, k2, k3⟩ := hl u cL cR h1 h2 hne
      exact Carc.inH (Qarc.tL h1 h2 (k1.1 h3) (fun h' => h4 (k2.2 h')) (by rw [← k3]; exact h5))
    | @tR u cL cR i j h1 h2 h3 h4 h5 =>
      have hne : cL ≠ cR := fun e => h4 (e ▸ h3)
      obtain ⟨k1, k2, k3⟩ := hl u cL cR h1 h2 hne
      exact Carc.inH (Qarc.tR h1 h2 (k1.1 h3) (fun h' => h4 (k2.2 h')) (by rw [← k3]; exact h5))
  | @cross x a a' hx h1 h2 =>
    rw [hlab x hx]
    exact Carc.cross hx h1 h2
  | @back x a a' hx h1 h2 =>
    rw [hlab x hx]
    exact Carc.back hx h1 h2

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} [NeZero b] {HT : Finset (Finset V)}
  {p : ℕ}

/-- The data at and from the position `z` are trivial unless they concern valid positions at
one node. -/
def CleanAt (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) (z : Pos V) : Prop :=
  (χ.out z → z.Valid HT p) ∧
  (∀ z', χ.isLeft z z' → z.Valid HT p ∧ z'.Valid HT p ∧ z'.host HT = z.host HT) ∧
  (∀ z', ¬ (z.Valid HT p ∧ z'.Valid HT p ∧ z'.host HT = z.host HT) → χ.φ z z' = id) ∧
  (¬ z.Valid HT p → χ.M z = fun _ _ => false) ∧ (¬ z.Valid HT p → χ.lab z = 0)

/-- Clean choices: no data outside the valid positions. -/
def Clean (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) : Prop := ∀ z, χ.CleanAt HT p z

lemma sel_cleanAt {S : Set (Finset V)} {f : Finset V → Config V b} {z : Pos V}
    (h : z.host HT ∈ S → (f (z.host HT)).CleanAt HT p z) : (sel HT S f).CleanAt HT p z := by
  by_cases hz : z.host HT ∈ S
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h hz
    refine ⟨fun h' => h1 h'.2, fun z' h' => h2 z' h'.2, fun z' h' => ?_, fun h' => ?_,
      fun h' => ?_⟩
    · simp only [sel, ite_eq_left hz]; exact h3 z' h'
    · simp only [sel, ite_eq_left hz]; exact h4 h'
    · simp only [sel, ite_eq_left hz]; exact h5 h'
  · refine ⟨fun h' => absurd h'.1 hz, fun z' h' => absurd h'.1 hz, fun z' _ => ?_, fun _ => ?_,
      fun _ => ?_⟩
    · simp only [sel, ite_eq_right hz]
    · simp only [sel, ite_eq_right hz]
    · simp only [sel, ite_eq_right hz]

lemma cleanAt_of_sel {S : Set (Finset V)} {f : Finset V → Config V b} {z : Pos V}
    (h : (sel HT S f).CleanAt HT p z) (hz : z.host HT ∈ S) :
    (f (z.host HT)).CleanAt HT p z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun h' => h1 ⟨hz, h'⟩, fun z' h' => h2 z' ⟨hz, h'⟩, fun z' h' => ?_, fun h' => ?_,
    fun h' => ?_⟩
  · have := h3 z' h'; simp only [sel, ite_eq_left hz] at this; exact this
  · have := h4 h'; simp only [sel, ite_eq_left hz] at this; exact this
  · have := h5 h'; simp only [sel, ite_eq_left hz] at this; exact this

lemma sel_clean {S : Set (Finset V)} {χ : Config V b} (h : χ.Clean HT p) :
    (sel HT S fun _ => χ).Clean HT p :=
  fun z => sel_cleanAt fun _ => h z

open Classical in
/-- Cleaning: forget the data outside the valid positions. -/
noncomputable def cleanCfg (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) : Config V b where
  act := χ.act
  loc := χ.loc
  out z := z.Valid HT p ∧ χ.out z
  isLeft z z' := (z.Valid HT p ∧ z'.Valid HT p ∧ z'.host HT = z.host HT) ∧ χ.isLeft z z'
  φ z z' := if z.Valid HT p ∧ z'.Valid HT p ∧ z'.host HT = z.host HT then χ.φ z z' else id
  M z := if z.Valid HT p then χ.M z else fun _ _ => false
  lab z := if z.Valid HT p then χ.lab z else 0

lemma cleanCfg_clean (χ : Config V b) : (cleanCfg HT p χ).Clean HT p := by
  intro z
  refine ⟨fun h => h.1, fun z' h => h.1, fun z' h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [cleanCfg, ite_eq_right h]
  · simp only [cleanCfg, ite_eq_right h]
  · simp only [cleanCfg, ite_eq_right h]

variable {χ : Config V b}

lemma cleanCfg_harc (hv : χ.Valid HT p) : (cleanCfg HT p χ).harc = χ.harc := by
  funext a u
  apply propext
  unfold harc outN inN
  dsimp only [cleanCfg]
  constructor
  · rintro ((h | ⟨h1, h2, h3, -, h4⟩) | (h | ⟨h1, h2, h3, h4⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, fun h' => h4 ⟨hv.valid_of_act h3, h'⟩⟩)
  · rintro ((h | ⟨h1, h2, h3, h4⟩) | (h | ⟨h1, h2, h3, h4⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2, h3, hv.valid_of_act h3, h4⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, fun h' => h4 h'.2⟩)

lemma cleanCfg_out (hv : χ.Valid HT p) {z : Pos V} (hz : χ.act z) :
    (cleanCfg HT p χ).out z ↔ χ.out z :=
  ⟨fun h => h.2, fun h => ⟨hv.valid_of_act hz, h⟩⟩

lemma cleanCfg_isLeft (hv : χ.Valid HT p) {z c : Pos V} (hl : χ.loc z c) :
    (cleanCfg HT p χ).isLeft z c ↔ χ.isLeft z c := by
  obtain ⟨k1, k2, k3, -⟩ := hv.loc_spec hl
  exact ⟨fun h => h.2, fun h => ⟨⟨hv.valid_of_act k1, hv.valid_of_act k2, k3⟩, h⟩⟩

lemma cleanCfg_locOK (hv : χ.Valid HT p) {r : Finset V} (hok : χ.LocOK HT p r) :
    (cleanCfg HT p χ).LocOK HT p r where
  valid z hz ha := hok.valid z hz ha
  loc z z' hz hl := hok.loc z z' hz hl
  port z hz ha hp := by
    have := hok.port z hz ha hp
    unfold PortCond at this ⊢
    rw [cleanCfg_out hv ha]
    exact this
  tgt z hz ha ht := by
    obtain ⟨h1, h2⟩ := hok.tgt z hz ha ht
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨cL, cR, hne, hL, hR, hall, hlL, hlR⟩ | h0
    · exact Or.inl ⟨cL, cR, hne, hL, hR, hall, (cleanCfg_isLeft hv hL).2 hlL,
        fun h => hlR ((cleanCfg_isLeft hv hR).1 h)⟩
    · exact Or.inr h0
  leaf1 h1 := hok.leaf1 h1
  leaf2 h1 := hok.leaf2 h1

lemma cleanCfg_valid (hv : χ.Valid HT p) : (cleanCfg HT p χ).Valid HT p where
  loc_ok r hr := cleanCfg_locOK hv (hv.loc_ok r hr)
  act_host := hv.act_host
  loc_host := hv.loc_host
  cons t i := by
    obtain ⟨h1, h2⟩ := hv.cons t i
    refine ⟨h1, fun ha => ?_⟩
    rw [cleanCfg_out hv ha, cleanCfg_out hv (h1.1 ha)]
    exact h2 ha

lemma cleanCfg_good {ρ : Pos V} (hg : χ.Good HT p ρ) : (cleanCfg HT p χ).Good HT p ρ where
  valid := cleanCfg_valid hg.valid
  conn := by
    unfold Connected
    rw [cleanCfg_harc hg.valid]
    exact hg.conn
  root := hg.root
  uniq := hg.uniq

variable [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {leftT : Finset V → Finset V}
  {w : ℕ}

omit [DecidableRel G.Adj] in
/-- Cleaning a good configuration does not change the comparison graphs. -/
lemma cleanCfg_cmp (hT : IsHier univ HT) {ρ : Pos V} (hg : χ.Good HT p ρ)
    (ET : ClassEnc G HT leftT w) (e : Bool) :
    cmpGraph ET (cleanCfg HT p χ) e = cmpGraph ET χ e := by
  have hv := hg.valid
  have hhat : (cleanCfg HT p χ).hat HT = χ.hat HT := rfl
  have hφ : ∀ a u c, χ.harc a u → χ.harc u c →
      (cleanCfg HT p χ).encH.φ u c = χ.encH.φ u c := by
    intro a u c _ huc
    by_cases hp : u.IsPort
    · simp only [encH, hp, ↓reduceIte]
    · have ht : u.IsTgt := (Pos.isPort_or_isTgt u).resolve_left hp
      have hl := (hv.harc_of_tgt ht).1 huc
      obtain ⟨k1, k2, k3, -⟩ := hv.loc_spec hl
      have hc : u.Valid HT p ∧ c.Valid HT p ∧ c.host HT = u.host HT :=
        ⟨hv.valid_of_act k1, hv.valid_of_act k2, k3⟩
      simp only [encH, hp, ↓reduceIte, cleanCfg, hc, and_self]
  have hl : ∀ u cL cR, χ.harc u cL → χ.harc u cR → cL ≠ cR →
      ((cleanCfg HT p χ).encH.left u cL ↔ χ.encH.left u cL) ∧
      ((cleanCfg HT p χ).encH.left u cR ↔ χ.encH.left u cR) ∧
      (cleanCfg HT p χ).encH.M u = χ.encH.M u := by
    intro u cL cR hL hR hne
    by_cases hp : u.IsPort
    · exact absurd (hv.port_out_unique hp hL hR) hne
    · have ht : u.IsTgt := (Pos.isPort_or_isTgt u).resolve_left hp
      have hlL := (hv.harc_of_tgt ht).1 hL
      have hlR := (hv.harc_of_tgt ht).1 hR
      have hu : u.Valid HT p := hv.valid_of_act (hv.loc_spec hlL).1
      refine ⟨cleanCfg_isLeft hv hlL, cleanCfg_isLeft hv hlR, ?_⟩
      simp only [encH, cleanCfg, hu, ↓reduceIte]
  have hlab : ∀ X, LeafT X → (cleanCfg HT p χ).encH.lab (χ.hat HT (pick X)) =
      χ.encH.lab (χ.hat HT (pick X)) := by
    rintro X ⟨x, rfl⟩
    rw [pick_singleton]
    have hx : (χ.hat HT x).Valid HT p := hv.valid_of_act (hg.hat_spec hT x).2.1
    simp only [encH, cleanCfg, hx, ↓reduceIte]
  funext ω ω' j
  apply propext
  constructor
  · intro h
    change Carc (hArc HT) (encOf leftT ET) (cleanCfg HT p χ).harc (cleanCfg HT p χ).encH LeafT
      (fun X => (cleanCfg HT p χ).hat HT (pick X)) e ω ω' j at h
    rw [cleanCfg_harc hv, hhat] at h
    exact Carc.congr_enc hφ hl hlab h
  · intro h
    change Carc (hArc HT) (encOf leftT ET) (cleanCfg HT p χ).harc (cleanCfg HT p χ).encH LeafT
      (fun X => (cleanCfg HT p χ).hat HT (pick X)) e ω ω' j
    rw [cleanCfg_harc hv, hhat]
    exact Carc.congr_enc (fun a u c h1 h2 => (hφ a u c h1 h2).symm)
      (fun u cL cR h1 h2 h3 => by
        obtain ⟨k1, k2, k3⟩ := hl u cL cR h1 h2 h3
        exact ⟨k1.symm, k2.symm, k3.symm⟩)
      (fun X hX => (hlab X hX).symm) h

omit [DecidableRel G.Adj] in
lemma cleanCfg_noBadWalk (hT : IsHier univ HT) {ρ : Pos V} (hg : χ.Good HT p ρ)
    (ET : ClassEnc G HT leftT w) : NoBadWalk ET (cleanCfg HT p χ) ↔ NoBadWalk ET χ := by
  unfold NoBadWalk
  simp only [cleanCfg_cmp hT hg ET]

end Config

end CwApprox
