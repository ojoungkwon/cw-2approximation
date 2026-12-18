import CwApprox.Local

/-!
# Helpers for the dynamic programming: restrictions, agreement, consistency
-/

open Finset Relation

namespace CwApprox

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {HT : Finset (Finset V)} {p : ℕ}

/-- Local arcs join positions at the same node. -/
def SameHost (HT : Finset (Finset V)) (χ : Config V b) : Prop :=
  ∀ z z' : Pos V, χ.loc z z' → z'.host HT = z.host HT

omit [Fintype V] [DecidableEq V] in
lemma ext' {χ χ' : Config V b} (h1 : ∀ z, χ.act z ↔ χ'.act z)
    (h2 : ∀ z z', χ.loc z z' ↔ χ'.loc z z') (h3 : ∀ z, χ.out z ↔ χ'.out z)
    (h4 : ∀ z z', χ.isLeft z z' ↔ χ'.isLeft z z') (h5 : χ.φ = χ'.φ) (h6 : χ.M = χ'.M)
    (h7 : χ.lab = χ'.lab) : χ = χ' := by
  cases χ; cases χ'
  simp only [Config.mk.injEq]
  exact ⟨funext fun z => propext (h1 z), funext fun z => funext fun z' => propext (h2 z z'),
    funext fun z => propext (h3 z), funext fun z => funext fun z' => propext (h4 z z'), h5, h6, h7⟩

variable [NeZero b]

lemma sel_sameHost (S : Set (Finset V)) (f : Finset V → Config V b) :
    SameHost HT (sel HT S f) := fun _ _ h => h.2.1

/-- `sel` only depends on the choices inside `S`. -/
lemma sel_congr {S : Set (Finset V)} {f f' : Finset V → Config V b}
    (h : ∀ z : Pos V, z.host HT ∈ S → AgreeOn HT {z.host HT} (f (z.host HT)) (f' (z.host HT))) :
    sel HT S f = sel HT S f' := by
  apply ext'
  · intro z
    simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).1).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).1).2 h2⟩⟩
  · intro z z'
    simp only [sel]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ((h z h1 z rfl).2.2.1 z').1 h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ((h z h1 z rfl).2.2.1 z').2 h3⟩⟩
  · intro z
    simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).2.1).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).2.1).2 h2⟩⟩
  · intro z z'
    simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).2.2.2.1 z').1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, ((h z h1 z rfl).2.2.2.1 z').2 h2⟩⟩
  · funext z
    simp only [sel]
    split_ifs with h1
    · exact (h z h1 z rfl).2.2.2.2.1
    · rfl
  · funext z
    simp only [sel]
    split_ifs with h1
    · exact (h z h1 z rfl).2.2.2.2.2.1
    · rfl
  · funext z
    simp only [sel]
    split_ifs with h1
    · exact (h z h1 z rfl).2.2.2.2.2.2
    · rfl

/-- Restricting twice. -/
lemma sel_sel {S S' : Set (Finset V)} (hS : S ⊆ S') (f : Finset V → Config V b) :
    sel HT S (fun _ => sel HT S' f) = sel HT S f := by
  apply ext'
  · intro z; simp only [sel]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hS h1, h2⟩⟩
  · intro z z'; simp only [sel]
    exact ⟨fun ⟨h1, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hS h1, h2, h3⟩⟩
  · intro z; simp only [sel]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hS h1, h2⟩⟩
  · intro z z'; simp only [sel]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hS h1, h2⟩⟩
  · funext z; simp only [sel]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hS h1) h2
  · funext z; simp only [sel]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hS h1) h2
  · funext z; simp only [sel]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hS h1) h2

/-- `sel` agrees with the configuration it keeps. -/
lemma sel_agree_self {S : Set (Finset V)} (χ : Config V b) (hχ : SameHost HT χ) :
    AgreeOn HT S (sel HT S fun _ => χ) χ :=
  sel_agree subset_rfl (fun _r _ _z _ => ⟨Iff.rfl, Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    rfl, rfl, rfl⟩) (fun z z' h _ => hχ z z' h)

lemma agree_sel_sel {S S' N : Set (Finset V)} {χ : Config V b} (hN : N ⊆ S) (hN' : N ⊆ S') :
    AgreeOn HT N (sel HT S fun _ => χ) (sel HT S' fun _ => χ) := by
  intro z hz
  have h1 := hN hz
  have h2 := hN' hz
  refine ⟨?_, ?_, fun z' => ?_, fun z' => ?_, ?_, ?_, ?_⟩ <;> simp [sel, h1, h2]

section Transfer

variable {χ₁ χ₂ : Config V b} {t : Finset V}

omit [NeZero b] in
lemma loc_at (s₁ : SameHost HT χ₁) (s₂ : SameHost HT χ₂) (h : AgreeOn HT {t} χ₁ χ₂) {z : Pos V}
    (hz : z.host HT = t) : (∀ a, χ₁.loc a z ↔ χ₂.loc a z) ∧ (∀ c, χ₁.loc z c ↔ χ₂.loc z c) := by
  refine ⟨fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun c => (h z hz).2.2.1 c⟩
  · have hat : a.host HT = t := (s₁ a z ha).symm.trans hz
    exact ((h a hat).2.2.1 z).1 ha
  · have hat : a.host HT = t := (s₂ a z ha).symm.trans hz
    exact ((h a hat).2.2.1 z).2 ha

omit [NeZero b] in
/-- The local conditions at `t` depend only on the choices at `t`. -/
lemma locOK_transfer (s₁ : SameHost HT χ₁) (s₂ : SameHost HT χ₂) (h : AgreeOn HT {t} χ₁ χ₂)
    (hok : χ₁.LocOK HT p t) : χ₂.LocOK HT p t := by
  have hl := fun (z : Pos V) (hz : z.host HT = t) => loc_at s₁ s₂ h hz
  have ha := fun (z : Pos V) (hz : z.host HT = t) => (h z hz).1
  have ho := fun (z : Pos V) (hz : z.host HT = t) => (h z hz).2.1
  have hL := fun (z : Pos V) (hz : z.host HT = t) => (h z hz).2.2.2.1
  have hleaf : ∀ z, z.host HT = t → (χ₁.LeafPos z ↔ χ₂.LeafPos z) := by
    intro z hz
    simp only [LeafPos, Out0, ha z hz, (hl z hz).2]
  refine ⟨fun z hz hz2 => hok.valid z hz ((ha z hz).2 hz2), fun z z' hz hloc => ?_,
    fun z hz hz2 hp => ?_, fun z hz hz2 ht => ?_, fun h1 => ?_, fun h1 z hz hz2 => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := hok.loc z z' hz (((hl z hz).2 z').2 hloc)
    exact ⟨(ha z hz).1 k1, (ha z' k3).1 k2, k3, k4⟩
  · have := hok.port z hz ((ha z hz).2 hz2) hp
    simp only [PortCond, (hl z hz).1, (hl z hz).2, ho z hz] at this ⊢
    exact this
  · have := hok.tgt z hz ((ha z hz).2 hz2) ht
    simp only [TgtCond, Out2, Out0, (hl z hz).1, (hl z hz).2, hL z hz] at this ⊢
    exact this
  · obtain ⟨z, hz, hlp, huniq⟩ := hok.leaf1 h1
    refine ⟨z, hz, (hleaf z hz).1 hlp, fun z' hz' hlp' => huniq z' hz' ((hleaf z' hz').2 hlp')⟩
  · exact hok.leaf2 h1 z hz ((hleaf z hz).2 hz2)

omit [NeZero b] in
/-- The arcs of `H` at a position whose node and partner's node lie where two configurations
agree. -/
lemma harc_congr' {R : Set (Finset V)} (s₁ : SameHost HT χ₁) (s₂ : SameHost HT χ₂)
    (h : AgreeOn HT R χ₁ χ₂) {u : Pos V} (hu : u.host HT ∈ R) (hpu : u.partner.host HT ∈ R)
    (v : Pos V) : (χ₁.harc u v ↔ χ₂.harc u v) ∧ (χ₁.harc v u ↔ χ₂.harc v u) := by
  by_cases hv : v.host HT ∈ R
  · exact ⟨harc_congr h hu hv, harc_congr h hv hu⟩
  · have hvu : v ≠ u.partner := fun e => hv (e ▸ hpu)
    have huv : u ≠ v.partner := fun e => hvu (by rw [e, Pos.partner_partner])
    have no : ∀ χ : Config V b, SameHost HT χ → ¬ χ.harc u v ∧ ¬ χ.harc v u := by
      intro χ sh
      refine ⟨?_, ?_⟩
      · rintro ((hl | ⟨-, e, -⟩) | (hl | ⟨-, e, -⟩))
        · exact hv ((sh u v hl).symm ▸ hu)
        · exact hvu e
        · exact hv ((sh u v hl).symm ▸ hu)
        · exact huv e
      · rintro ((hl | ⟨-, e, -⟩) | (hl | ⟨-, e, -⟩))
        · exact hv ((sh v u hl) ▸ hu)
        · exact huv e
        · exact hv ((sh v u hl) ▸ hu)
        · exact hvu e
    exact ⟨iff_of_false (no χ₁ s₁).1 (no χ₂ s₂).1, iff_of_false (no χ₁ s₁).2 (no χ₂ s₂).2⟩

end Transfer

section Sel

lemma sel_congr_fun {S : Set (Finset V)} {f f' : Finset V → Config V b}
    (h : ∀ r ∈ S, f r = f' r) : sel HT S f = sel HT S f' := by
  apply ext'
  · intro z; simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h _ h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h _ h1).symm ▸ h2⟩⟩
  · intro z z'; simp only [sel]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h _ h1 ▸ h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h _ h1).symm ▸ h3⟩⟩
  · intro z; simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h _ h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h _ h1).symm ▸ h2⟩⟩
  · intro z z'; simp only [sel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h _ h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h _ h1).symm ▸ h2⟩⟩
  · funext z; simp only [sel]; split_ifs with h1 <;> [rw [h _ h1]; rfl]
  · funext z; simp only [sel]; split_ifs with h1 <;> [rw [h _ h1]; rfl]
  · funext z; simp only [sel]; split_ifs with h1 <;> [rw [h _ h1]; rfl]

/-- Gluing single-node restrictions of one configuration. -/
lemma sel_pointwise (S : Set (Finset V)) (χ : Config V b) :
    sel HT S (fun r => sel HT {r} fun _ => χ) = sel HT S fun _ => χ := by
  apply ext'
  · intro z; simp [sel]
  · intro z z'; simp only [sel, Set.mem_singleton_iff, true_and]
    exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h2, h3⟩⟩
  · intro z; simp [sel]
  · intro z z'; simp [sel]
  · funext z; simp [sel]
  · funext z; simp [sel]
  · funext z; simp [sel]

/-- Two restrictions agree where neither has choices. -/
lemma agree_sel_out {S S' N : Set (Finset V)} (f f' : Finset V → Config V b)
    (hN : ∀ r ∈ N, r ∉ S ∧ r ∉ S') : AgreeOn HT N (sel HT S f) (sel HT S' f') := by
  intro z hz
  obtain ⟨h1, h2⟩ := hN _ hz
  obtain ⟨a1, a2, a3, a4⟩ := agree_outside (HT := HT) (f := f) (f' := f') N hN z hz
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_⟩ <;> simp [sel, h1, h2]

omit [NeZero b] in
lemma AgreeOn.union {N N' : Set (Finset V)} {χ χ' : Config V b} (h : AgreeOn HT N χ χ')
    (h' : AgreeOn HT N' χ χ') : AgreeOn HT (N ∪ N') χ χ' := by
  rintro z (hz | hz)
  · exact h z hz
  · exact h' z hz

end Sel

end Config

end CwApprox
