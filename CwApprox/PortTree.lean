import CwApprox.PortGraph

/-!
# The port graph is a tree

If consistent local choices yield a connected `H` with exactly one root `ρ`, then every position
reaches `ρ` by following in-neighbours, so `H` is a rooted tree (`Good.tree`).  The target leaves
are the positions `x̂ = hat x` (one at each leaf `{x}` of `T`), and every position lies above some
target leaf.
-/

open Finset Relation

namespace CwApprox

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {χ : Config V b}
  {HT : Finset (Finset V)} {p : ℕ}

/-- Valid, connected, with the unique root `ρ`. -/
structure Good (χ : Config V b) (HT : Finset (Finset V)) (p : ℕ) (ρ : Pos V) : Prop where
  valid : χ.Valid HT p
  conn : χ.Connected
  root : χ.IsRoot ρ
  uniq : ∀ z, χ.IsRoot z → z = ρ

open Classical in
/-- The in-neighbour of a position (the position itself if there is none). -/
noncomputable def hpar (χ : Config V b) (z : Pos V) : Pos V :=
  if h : ∃ a, χ.harc a z then h.choose else z

omit [Fintype V] [DecidableEq V] in
lemma hpar_spec {z : Pos V} (h : ∃ a, χ.harc a z) : χ.harc (χ.hpar z) z := by
  unfold hpar; rw [dite_eq_left h]; exact h.choose_spec

lemma Valid.hpar_eq (hv : χ.Valid HT p) {a z : Pos V} (h : χ.harc a z) : χ.hpar z = a :=
  hv.in_unique (hpar_spec ⟨a, h⟩) h

open Classical in
/-- The depth: the number of steps to the root. -/
noncomputable def hdepth (χ : Config V b) (ρ : Pos V) (z : Pos V) : ℕ :=
  if h : ∃ n, χ.hpar^[n] z = ρ then Nat.find h else 0

namespace Good

variable {ρ : Pos V} (hg : χ.Good HT p ρ)
include hg

lemma not_harc_root {a : Pos V} : ¬ χ.harc a ρ := by
  intro h
  rw [hg.valid.harc_tgt hg.root.2.1] at h
  exact hg.root.2.2 a h

lemma has_in {z : Pos V} (hz : χ.act z) (hne : z ≠ ρ) : ∃ a, χ.harc a z := by
  rcases Pos.isPort_or_isTgt z with hp | ht
  · exact hg.valid.port_has_in hp hz
  · by_contra h
    push Not at h
    apply hne
    refine hg.uniq z ⟨hz, ht, fun a ha => h a ?_⟩
    exact (hg.valid.harc_tgt ht).2 ha

lemma chain {z : Pos V} (hz : χ.act z) : ∃ n, χ.hpar^[n] z = ρ := by
  have hu := hg.conn ρ z hg.root.1 hz
  clear hz
  induction hu with
  | refl => exact ⟨0, rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    rcases hyz with h | h
    · refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, hg.valid.hpar_eq h, hn]
    · have hyρ : y ≠ ρ := fun e => hg.not_harc_root (e ▸ h)
      cases n with
      | zero => exact absurd hn hyρ
      | succ m =>
        refine ⟨m, ?_⟩
        rw [Function.iterate_succ_apply, hg.valid.hpar_eq h] at hn
        exact hn

lemma depth_spec {z : Pos V} (hz : χ.act z) : χ.hpar^[χ.hdepth ρ z] z = ρ := by
  unfold hdepth
  rw [dite_eq_left (hg.chain hz)]
  exact Nat.find_spec (hg.chain hz)

lemma depth_le {z : Pos V} {n : ℕ} (h : χ.hpar^[n] z = ρ) : χ.hdepth ρ z ≤ n := by
  unfold hdepth
  rw [dite_eq_left ⟨n, h⟩]
  exact Nat.find_min' _ h

lemma depth_arc {a u : Pos V} (h : χ.harc a u) : χ.hdepth ρ u = χ.hdepth ρ a + 1 := by
  obtain ⟨ha, hu⟩ := hg.valid.harc_act h
  have hpu := hg.valid.hpar_eq h
  have hne : u ≠ ρ := fun e => hg.not_harc_root (e ▸ h)
  apply le_antisymm
  · apply hg.depth_le
    rw [Function.iterate_succ_apply, hpu, hg.depth_spec ha]
  · have hs := hg.depth_spec hu
    cases hd : χ.hdepth ρ u with
    | zero => rw [hd] at hs; exact absurd hs hne
    | succ m =>
      rw [hd, Function.iterate_succ_apply, hpu] at hs
      have := hg.depth_le hs
      omega

/-- The port graph as a rooted tree. -/
noncomputable def tree : RTree (Pos V) where
  arc := χ.harc
  depth := χ.hdepth ρ
  depth_arc := fun h => hg.depth_arc h
  in_unique := fun h h' => hg.valid.in_unique h h'

lemma tree_arc : hg.tree.arc = χ.harc := rfl

lemma anc_act {z y : Pos V} (h : hg.tree.anc z y) (hz : χ.act z) : χ.act y := by
  rcases ReflTransGen.cases_tail h with rfl | ⟨w, -, hw⟩
  · exact hz
  · exact (hg.valid.harc_act hw).2

lemma anc_act' {z y : Pos V} (h : hg.tree.anc z y) (hy : χ.act y) : χ.act z := by
  rcases ReflTransGen.cases_head h with rfl | ⟨w, hw, -⟩
  · exact hy
  · exact (hg.valid.harc_act hw).1

lemma root_anc {z : Pos V} (hz : χ.act z) : hg.tree.anc ρ z := by
  obtain ⟨n, hn⟩ := hg.chain hz
  induction n generalizing z with
  | zero => rw [Function.iterate_zero_apply] at hn; rw [hn]; exact ReflTransGen.refl
  | succ n ih =>
    by_cases hzρ : z = ρ
    · rw [hzρ]; exact ReflTransGen.refl
    · have hin := hg.has_in hz hzρ
      have h := hpar_spec hin
      rw [Function.iterate_succ_apply] at hn
      exact ReflTransGen.tail (ih (hg.valid.harc_act h).1 hn) h

/-! ### Target leaves -/

lemma leaf_at (x : V) (hx : ({x} : Finset V) ∈ HT) :
    ∃ z, z.host HT = {x} ∧ χ.LeafPos z ∧ ∀ z', z'.host HT = {x} → χ.LeafPos z' → z' = z :=
  (hg.valid.loc_ok _ hx).leaf1 (card_singleton x)

end Good

open Classical in
/-- The target leaf `x̂` at the leaf `{x}` of `T`. -/
noncomputable def hat (χ : Config V b) (HT : Finset (Finset V)) (x : V) : Pos V :=
  if h : ∃ z, z.host HT = {x} ∧ χ.LeafPos z then h.choose else .tgt {x} 0

namespace Good

variable {ρ : Pos V} (hg : χ.Good HT p ρ) (hT : IsHier univ HT)
include hg hT

lemma hat_spec (x : V) : (χ.hat HT x).host HT = {x} ∧ χ.LeafPos (χ.hat HT x) := by
  obtain ⟨z, h1, h2, -⟩ := hg.leaf_at x (hT.singleton_mem x (mem_univ x))
  have hex : ∃ z, z.host HT = {x} ∧ χ.LeafPos z := ⟨z, h1, h2⟩
  unfold hat
  rw [dite_eq_left hex]
  exact hex.choose_spec

lemma hat_act (x : V) : χ.act (χ.hat HT x) := (hg.hat_spec hT x).2.1

lemma hat_tgt (x : V) : (χ.hat HT x).IsTgt := (hg.hat_spec hT x).2.2.1

lemma hat_inj {x y : V} (h : χ.hat HT x = χ.hat HT y) : x = y := by
  have h1 := (hg.hat_spec hT x).1
  have h2 := (hg.hat_spec hT y).1
  rw [h] at h1
  rw [h1] at h2
  exact singleton_injective h2

lemma hat_leaf (x : V) : IsLeafOf χ.harc (χ.hat HT x) := by
  intro c h
  rw [hg.valid.harc_of_tgt (hg.hat_tgt hT x)] at h
  exact (hg.hat_spec hT x).2.2.2 c h

lemma hat_has_par (x : V) : ∃ a, χ.harc a (χ.hat HT x) := by
  have hz := hg.hat_act hT x
  have hc := (hg.valid.locOK_at hz).tgt _ rfl hz (hg.hat_tgt hT x)
  rcases hc.2 with ⟨cL, -, -, hL, -⟩ | ⟨-, a, ha⟩
  · exact absurd hL ((hg.hat_spec hT x).2.2.2 cL)
  · exact ⟨a, (hg.valid.harc_tgt (hg.hat_tgt hT x)).2 ha⟩

/-- Every active position without children is a target leaf `x̂`. -/
lemma leaf_eq_hat {z : Pos V} (hz : χ.act z) (hl : IsLeafOf χ.harc z) : ∃ x, z = χ.hat HT x := by
  rcases Pos.isPort_or_isTgt z with hp | ht
  · obtain ⟨c, hc⟩ := hg.valid.port_has_out hp hz
    exact absurd hc (hl c)
  · have hlp : χ.LeafPos z := ⟨hz, ht, fun c h => hl c ((hg.valid.harc_of_tgt ht).2 h)⟩
    have hr := hg.valid.act_host z hz
    have hok := hg.valid.loc_ok _ hr
    have hcard : (z.host HT).card = 1 := by
      by_contra hne
      have : 1 < (z.host HT).card := by have := hT.card_pos hr; omega
      exact hok.leaf2 this z rfl hlp
    obtain ⟨x, hx⟩ := card_eq_one.1 hcard
    refine ⟨x, ?_⟩
    obtain ⟨z₀, -, -, huniq⟩ := hg.leaf_at x (hT.singleton_mem x (mem_univ x))
    rw [huniq z hx hlp, huniq _ (hg.hat_spec hT x).1 (hg.hat_spec hT x).2]

/-- Every active position lies above some target leaf. -/
lemma exists_hat_below {z : Pos V} (hz : χ.act z) : ∃ x, hg.tree.anc z (χ.hat HT x) := by
  classical
  suffices key : ∀ n, ∀ z, χ.act z →
      ((Pos.all HT p).filter fun y => hg.tree.anc z y).card = n →
      ∃ x, hg.tree.anc z (χ.hat HT x) from key _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hz hn
  by_cases hl : IsLeafOf χ.harc z
  · obtain ⟨x, rfl⟩ := hg.leaf_eq_hat hT hz hl
    exact ⟨x, ReflTransGen.refl⟩
  · simp only [IsLeafOf, not_forall, not_not] at hl
    obtain ⟨c, hc⟩ := hl
    have hcact := (hg.valid.harc_act hc).2
    have hsub : ((Pos.all HT p).filter fun y => hg.tree.anc c y) ⊂
        ((Pos.all HT p).filter fun y => hg.tree.anc z y) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩
      · intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨hy.1, ReflTransGen.head hc hy.2⟩
      · have hzm : z ∈ (Pos.all HT p).filter fun y => hg.tree.anc z y :=
          mem_filter.2 ⟨(Pos.mem_all HT).2 (hg.valid.valid_of_act hz), ReflTransGen.refl⟩
        rw [← e, mem_filter] at hzm
        have h1 := RTree.anc_depth hzm.2
        have h2 := hg.tree.depth_arc hc
        omega
    obtain ⟨x, hx⟩ := ih _ (hn ▸ card_lt_card hsub) c hcact rfl
    exact ⟨x, ReflTransGen.head hc hx⟩

end Good

end Config

end CwApprox
