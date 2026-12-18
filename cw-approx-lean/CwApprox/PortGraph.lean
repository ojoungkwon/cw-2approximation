import CwApprox.TreeT
import CwApprox.Routing

/-!
# Port graphs (Proposition 6.3: local choices and the graph `H`)

The input layout `T` is given by its clusters `HT`.  At each node `t` of `T` there are target
positions `tgt t i` (`i < 3p + 1`), and for each edge of `T` with lower node `t` there are `p`
pairs of matched ports: `lo t i` at `t` and `up t i` at `par t` (`i < p`).  In the notation of the
paper, `lo t i = P^i_{t, par t}` and `up t i = P^i_{par t, t}`.

A configuration `χ` collects the local choices at all nodes: the active positions, the local
arcs (between active positions at the same node), the direction of the arc joining each active
port to its partner (`out z`: the arc leaves `z`), the order of the two outgoing arcs at binary
targets, the maps, the adjacency tables and the leaf labels.  The arcs of `H` are the local arcs
and the arcs joining matched ports.  For a port `u`, the arc joining it to its partner is
recorded from both ends: `outN` reads it at its tail and `inN` at its head.  For consistent
choices the two readings agree (`Valid.harc_iff_outN`, `Valid.harc_iff_inN`).

`LocOK χ r` collects the local conditions at the node `r` (degrees, target leaves, validity of
the active positions); `Valid χ` asks for them at every node, for consistency at every edge, and
for no data outside the nodes of `T`.
-/

open Finset Relation

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The positions of the port graph. -/
inductive Pos (V : Type*) where
  /-- The target position `i` at the node `t`. -/
  | tgt : Finset V → ℕ → Pos V
  /-- The port `P^i_{t, par t}` at `t`. -/
  | lo : Finset V → ℕ → Pos V
  /-- The port `P^i_{par t, t}` at `par t`. -/
  | up : Finset V → ℕ → Pos V
  deriving DecidableEq

namespace Pos

variable (HT : Finset (Finset V))

/-- The node of `T` hosting a position. -/
def host : Pos V → Finset V
  | tgt t _ => t
  | lo t _ => t
  | up t _ => IsHier.par HT t

/-- The matched port. -/
def partner : Pos V → Pos V
  | tgt t i => tgt t i
  | lo t i => up t i
  | up t i => lo t i

/-- Ports. -/
def IsPort : Pos V → Prop
  | tgt _ _ => False
  | _ => True

/-- Target positions. -/
def IsTgt : Pos V → Prop
  | tgt _ _ => True
  | _ => False

/-- The positions that exist for the parameter `p`. -/
def Valid (p : ℕ) : Pos V → Prop
  | tgt t i => t ∈ HT ∧ i < 3 * p + 1
  | lo t i => t ∈ HT ∧ t ≠ univ ∧ i < p
  | up t i => t ∈ HT ∧ t ≠ univ ∧ i < p

omit [Fintype V] [DecidableEq V] in
lemma isPort_or_isTgt (z : Pos V) : z.IsPort ∨ z.IsTgt := by
  cases z <;> simp [IsPort, IsTgt]

omit [Fintype V] [DecidableEq V] in
lemma not_isPort_of_isTgt {z : Pos V} (h : z.IsTgt) : ¬ z.IsPort := by
  cases z <;> simp_all [IsPort, IsTgt]

omit [Fintype V] [DecidableEq V] in
lemma partner_partner (z : Pos V) : z.partner.partner = z := by cases z <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma partner_ne {z : Pos V} (h : z.IsPort) : z.partner ≠ z := by
  cases z <;> simp_all [IsPort, partner]

omit [Fintype V] [DecidableEq V] in
lemma isPort_partner {z : Pos V} (h : z.IsPort) : z.partner.IsPort := by
  cases z <;> simp_all [IsPort, partner]

/-- The finite set of all positions. -/
def all (p : ℕ) : Finset (Pos V) :=
  ((HT ×ˢ range (3 * p + 1)).image fun q => tgt q.1 q.2) ∪
  (((HT.erase univ) ×ˢ range p).image fun q => lo q.1 q.2) ∪
  (((HT.erase univ) ×ˢ range p).image fun q => up q.1 q.2)

lemma mem_all {p : ℕ} {z : Pos V} : z ∈ all HT p ↔ z.Valid HT p := by
  cases z <;> simp [all, Valid, and_assoc, and_comm, and_left_comm]

end Pos

/-- A configuration: local choices at all nodes of `T`, with labels in `Fin b`. -/
structure Config (V : Type*) (b : ℕ) where
  act : Pos V → Prop
  loc : Pos V → Pos V → Prop
  out : Pos V → Prop
  isLeft : Pos V → Pos V → Prop
  φ : Pos V → Pos V → Fin b → Fin b
  M : Pos V → Fin b → Fin b → Bool
  lab : Pos V → Fin b

namespace Config

variable {b : ℕ} (χ : Config V b)

/-- `c` is an out-neighbour of `u`, read at `u`. -/
def outN (u c : Pos V) : Prop :=
  χ.loc u c ∨ (u.IsPort ∧ c = u.partner ∧ χ.act u ∧ χ.out u)

/-- `a` is an in-neighbour of `u`, read at `u`. -/
def inN (a u : Pos V) : Prop :=
  χ.loc a u ∨ (u.IsPort ∧ a = u.partner ∧ χ.act u ∧ ¬ χ.out u)

/-- The arcs of `H`. -/
def harc (a u : Pos V) : Prop := χ.outN a u ∨ χ.inN a u

/-- A binary target: two outgoing arcs, ordered. -/
def Out2 (z : Pos V) : Prop :=
  ∃ cL cR, cL ≠ cR ∧ χ.loc z cL ∧ χ.loc z cR ∧ (∀ c, χ.loc z c → c = cL ∨ c = cR) ∧
    χ.isLeft z cL ∧ ¬ χ.isLeft z cR

/-- No outgoing local arc. -/
def Out0 (z : Pos V) : Prop := ∀ c, ¬ χ.loc z c

/-- The degree condition at an active port. -/
def PortCond (z : Pos V) : Prop :=
  (χ.out z → (∃ a, χ.loc a z ∧ ∀ a', χ.loc a' z → a' = a) ∧ ∀ c, ¬ χ.loc z c) ∧
  (¬ χ.out z → (∃ c, χ.loc z c ∧ ∀ c', χ.loc z c' → c' = c) ∧ ∀ a, ¬ χ.loc a z)

/-- The degree condition at an active target: `(0, 2)`, `(1, 2)` or `(1, 0)`. -/
def TgtCond (z : Pos V) : Prop :=
  (∀ a a', χ.loc a z → χ.loc a' z → a = a') ∧ (χ.Out2 z ∨ (χ.Out0 z ∧ ∃ a, χ.loc a z))

/-- A root: an active target without incoming arc. -/
def IsRoot (z : Pos V) : Prop := χ.act z ∧ z.IsTgt ∧ ∀ a, ¬ χ.loc a z

/-- A target leaf. -/
def LeafPos (z : Pos V) : Prop := χ.act z ∧ z.IsTgt ∧ χ.Out0 z

variable (HT : Finset (Finset V)) (p : ℕ)

/-- The local conditions at the node `r`. -/
structure LocOK (r : Finset V) : Prop where
  valid : ∀ z, z.host HT = r → χ.act z → z.Valid HT p
  loc : ∀ z z', z.host HT = r → χ.loc z z' → χ.act z ∧ χ.act z' ∧ z'.host HT = r ∧ z ≠ z'
  port : ∀ z, z.host HT = r → χ.act z → z.IsPort → χ.PortCond z
  tgt : ∀ z, z.host HT = r → χ.act z → z.IsTgt → χ.TgtCond z
  leaf1 : r.card = 1 → ∃ z, z.host HT = r ∧ χ.LeafPos z ∧
    ∀ z', z'.host HT = r → χ.LeafPos z' → z' = z
  leaf2 : 1 < r.card → ∀ z, z.host HT = r → ¬ χ.LeafPos z

/-- Consistency at the edge of `T` above `t`. -/
def ConsEdge (t : Finset V) : Prop :=
  ∀ i, (χ.act (.lo t i) ↔ χ.act (.up t i)) ∧ (χ.act (.lo t i) → (χ.out (.lo t i) ↔ ¬ χ.out (.up t i)))

/-- Consistent local choices satisfying all local conditions. -/
structure Valid : Prop where
  loc_ok : ∀ r ∈ HT, χ.LocOK HT p r
  act_host : ∀ z, χ.act z → z.host HT ∈ HT
  loc_host : ∀ z z', χ.loc z z' → z.host HT ∈ HT
  cons : ∀ t, χ.ConsEdge t

/-- Connectivity of the underlying undirected graph of `H`. -/
def Connected : Prop :=
  ∀ z z', χ.act z → χ.act z' → ReflTransGen (fun a c => χ.harc a c ∨ χ.harc c a) z z'

/-- Exactly one root. -/
def OneRoot : Prop := ∃ ρ, χ.IsRoot ρ ∧ ∀ z, χ.IsRoot z → z = ρ

variable {χ HT p}

namespace Valid

variable (hv : χ.Valid HT p)
include hv

lemma locOK_at {z : Pos V} (hz : χ.act z) : χ.LocOK HT p (z.host HT) :=
  hv.loc_ok _ (hv.act_host z hz)

lemma valid_of_act {z : Pos V} (hz : χ.act z) : z.Valid HT p :=
  (hv.locOK_at hz).valid z rfl hz

lemma loc_spec {z z' : Pos V} (h : χ.loc z z') :
    χ.act z ∧ χ.act z' ∧ z'.host HT = z.host HT ∧ z ≠ z' :=
  (hv.loc_ok _ (hv.loc_host z z' h)).loc z z' rfl h

lemma act_partner {z : Pos V} (hz : χ.act z) : χ.act z.partner := by
  cases z with
  | tgt t i => exact hz
  | lo t i => exact ((hv.cons t i).1).1 hz
  | up t i => exact ((hv.cons t i).1).2 hz

lemma out_partner {z : Pos V} (hp : z.IsPort) (hz : χ.act z) : χ.out z.partner ↔ ¬ χ.out z := by
  cases z with
  | tgt t i => exact absurd hp id
  | lo t i =>
    have := (hv.cons t i).2 hz
    show χ.out (.up t i) ↔ ¬ χ.out (.lo t i)
    tauto
  | up t i =>
    have := (hv.cons t i).2 (((hv.cons t i).1).2 hz)
    show χ.out (.lo t i) ↔ ¬ χ.out (.up t i)
    exact this

lemma outN_iff_inN {a u : Pos V} : χ.outN a u ↔ χ.inN a u := by
  unfold outN inN
  constructor
  · rintro (h | ⟨hp, rfl, ha, ho⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Pos.isPort_partner hp, (Pos.partner_partner a).symm, hv.act_partner ha, ?_⟩
      rw [hv.out_partner hp ha]; exact not_not.2 ho
  · rintro (h | ⟨hp, rfl, hu, ho⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Pos.isPort_partner hp, (Pos.partner_partner u).symm, hv.act_partner hu, ?_⟩
      rw [hv.out_partner hp hu]; exact ho

lemma harc_iff_outN {a u : Pos V} : χ.harc a u ↔ χ.outN a u := by
  unfold harc; rw [← hv.outN_iff_inN]; exact or_self_iff

lemma harc_iff_inN {a u : Pos V} : χ.harc a u ↔ χ.inN a u := by
  rw [hv.harc_iff_outN, hv.outN_iff_inN]

lemma harc_act {a u : Pos V} (h : χ.harc a u) : χ.act a ∧ χ.act u := by
  rw [hv.harc_iff_outN] at h
  rcases h with h | ⟨-, rfl, ha, -⟩
  · exact ⟨(hv.loc_spec h).1, (hv.loc_spec h).2.1⟩
  · exact ⟨ha, hv.act_partner ha⟩

/-- Arcs into a target are local. -/
lemma harc_tgt {a u : Pos V} (hu : u.IsTgt) : χ.harc a u ↔ χ.loc a u := by
  rw [hv.harc_iff_inN]
  unfold inN
  exact ⟨fun h => h.resolve_right fun h' => Pos.not_isPort_of_isTgt hu h'.1, Or.inl⟩

/-- Arcs out of a target are local. -/
lemma harc_of_tgt {u c : Pos V} (hu : u.IsTgt) : χ.harc u c ↔ χ.loc u c := by
  rw [hv.harc_iff_outN]
  unfold outN
  exact ⟨fun h => h.resolve_right fun h' => Pos.not_isPort_of_isTgt hu h'.1, Or.inl⟩

/-- Every position has at most one in-neighbour. -/
lemma in_unique {a a' u : Pos V} (h : χ.harc a u) (h' : χ.harc a' u) : a = a' := by
  have hu := (hv.harc_act h).2
  rcases Pos.isPort_or_isTgt u with hp | ht
  · have hc := (hv.locOK_at hu).port u rfl hu hp
    rw [hv.harc_iff_inN] at h h'
    by_cases ho : χ.out u
    · obtain ⟨⟨a₀, -, huniq⟩, -⟩ := hc.1 ho
      rcases h with h | ⟨-, -, -, hno⟩
      · rcases h' with h' | ⟨-, -, -, hno'⟩
        · rw [huniq a h, huniq a' h']
        · exact absurd ho hno'
      · exact absurd ho hno
    · obtain ⟨-, hnone⟩ := hc.2 ho
      rcases h with h | ⟨-, rfl, -⟩
      · exact absurd h (hnone a)
      · rcases h' with h' | ⟨-, rfl, -⟩
        · exact absurd h' (hnone a')
        · rfl
  · have hc := (hv.locOK_at hu).tgt u rfl hu ht
    rw [hv.harc_tgt ht] at h h'
    exact hc.1 a a' h h'

/-- A port has exactly one out-neighbour. -/
lemma port_out_unique {u c c' : Pos V} (hp : u.IsPort) (h : χ.harc u c) (h' : χ.harc u c') :
    c = c' := by
  have hu := (hv.harc_act h).1
  have hc := (hv.locOK_at hu).port u rfl hu hp
  rw [hv.harc_iff_outN] at h h'
  by_cases ho : χ.out u
  · obtain ⟨-, hnone⟩ := hc.1 ho
    rcases h with h | ⟨-, rfl, -⟩
    · exact absurd h (hnone c)
    · rcases h' with h' | ⟨-, rfl, -⟩
      · exact absurd h' (hnone c')
      · rfl
  · obtain ⟨⟨c₀, -, huniq⟩, -⟩ := hc.2 ho
    rcases h with h | ⟨-, -, -, hno⟩
    · rcases h' with h' | ⟨-, -, -, hno'⟩
      · rw [huniq c h, huniq c' h']
      · exact absurd hno' ho
    · exact absurd hno ho

lemma port_has_out {u : Pos V} (hp : u.IsPort) (hu : χ.act u) : ∃ c, χ.harc u c := by
  have hc := (hv.locOK_at hu).port u rfl hu hp
  by_cases ho : χ.out u
  · exact ⟨u.partner, Or.inl (Or.inr ⟨hp, rfl, hu, ho⟩)⟩
  · obtain ⟨⟨c, h, -⟩, -⟩ := hc.2 ho
    exact ⟨c, Or.inl (Or.inl h)⟩

lemma port_has_in {u : Pos V} (hp : u.IsPort) (hu : χ.act u) : ∃ a, χ.harc a u := by
  have hc := (hv.locOK_at hu).port u rfl hu hp
  by_cases ho : χ.out u
  · obtain ⟨⟨a, h, -⟩, -⟩ := hc.1 ho
    exact ⟨a, Or.inl (Or.inl h)⟩
  · exact ⟨u.partner, Or.inr (Or.inr ⟨hp, rfl, hu, ho⟩)⟩

/-- Hosts of adjacent positions are equal or adjacent in `T`. -/
lemma harc_host {a u : Pos V} (h : χ.harc a u) :
    u.host HT = a.host HT ∨ (a.IsPort ∧ u = a.partner) := by
  rw [hv.harc_iff_outN] at h
  rcases h with h | ⟨hp, rfl, -⟩
  · exact Or.inl (hv.loc_spec h).2.2.1
  · exact Or.inr ⟨hp, rfl⟩

end Valid

end Config

end CwApprox
