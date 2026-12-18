import CwApprox.Compress

/-!
# The number of states of the dynamic programming (Proposition 6.3)

A realizable state at a node `t` is determined by finitely many data (`code`):

* the clean local choice at the valid positions at `t` (`posAt`; at most `6p + 1` of them),
* the partition `𝒫_t` on these positions, and the two counts (capped at two),
* the relations `Reach_{t,0}`, `Reach_{t,1}` of both comparison graphs on the incidences carried
  by `t` (`Idx`): those of `T` (the three neighbors of `t`, labels in `[w]`, two directions) and
  those of `H` at the positions at `t` (four slots: the partner, the local in-neighbor and the
  two local out-neighbors; labels in `[b]`; two directions).

The other positions at `t` are inactive, and the other vertices carried by `t` lie on no arc of
the comparison graphs (`cmp_rel`); on them `𝒫_t` and `Reach_{t,j}` are trivial (`part_rule`,
`reach_rule`).  Different realizable states have different codes (`code_injOn`), and counting the
codes gives at most `2^{10000 ξ²}` realizable states at each node, `ξ = (p + 1)(w + b + 1)`
(`real_ncard_le`, `dpTab_ncard_le`), as stated in the proof of Proposition 6.3.  For the
compression step of Theorem 1.2 this is `2^{O(k¹⁰)}` (`step_table_ncard_le`).
-/

open Finset Relation

set_option synthInstance.maxSize 4096

namespace CwApprox

namespace MGraph

variable {Ω : Type*} {A : MGraph Ω}

lemma walk_eq_of_no_out {u : Ω} (hu : ∀ v j, ¬ A u v j) {i : ℕ} {y : Ω × ℕ}
    (h : walk A (u, i) y) : y = (u, i) := by
  rcases ReflTransGen.cases_head h with e | ⟨c, ⟨j, hA, -, -⟩, -⟩
  · exact e.symm
  · exact absurd hA (hu _ _)

lemma walk_eq_of_no_in {v : Ω} (hv : ∀ u j, ¬ A u v j) {x : Ω × ℕ} {j : ℕ}
    (h : walk A x (v, j)) : x = (v, j) := by
  rcases ReflTransGen.cases_tail h with e | ⟨c, -, ⟨j', hA, -, -⟩⟩
  · exact e.symm
  · exact absurd hA (hv _ _)

end MGraph

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

/-! ### Positions and incidences at a node -/

/-- The valid positions at the node `t`. -/
def posAt (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) : Finset (Pos V) :=
  (Pos.all HT p).filter fun z => z.host HT = t

omit [Nonempty V] in
lemma mem_posAt {t : Finset V} {z : Pos V} :
    z ∈ posAt HT p t ↔ z.Valid HT p ∧ z.host HT = t := by
  simp only [posAt, mem_filter, Pos.mem_all]

omit [Nonempty V] in
/-- At most `6p + 1` positions at a node: `3p + 1` target positions and `p` ports for each of
the at most three neighbors. -/
lemma card_posAt (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V) :
    (posAt HT p t).card ≤ 6 * p + 1 := by
  set A := (range (3 * p + 1)).image (Pos.tgt t)
  set B := (range p).image (Pos.lo t)
  set C := (range p).image (Pos.up (kid leftT t true))
  set D := (range p).image (Pos.up (kid leftT t false))
  have hsub : posAt HT p t ⊆ A ∪ B ∪ C ∪ D := by
    intro z hz
    rw [mem_posAt] at hz
    obtain ⟨hv, hh⟩ := hz
    simp only [A, B, C, D, mem_union, mem_image, mem_range]
    cases z with
    | tgt s i =>
      have hs : s = t := hh
      subst hs
      exact Or.inl (Or.inl (Or.inl ⟨i, hv.2, rfl⟩))
    | lo s i =>
      have hs : s = t := hh
      subst hs
      exact Or.inl (Or.inl (Or.inr ⟨i, hv.2.2, rfl⟩))
    | up s i =>
      obtain ⟨hs, hsu, hi⟩ := hv
      have hpar : IsHier.par HT s = t := hh
      obtain ⟨-, -, -, hk⟩ := hArc_child hT hl ⟨hs, hsu, hpar⟩
      rcases hk with hk | hk
      · exact Or.inl (Or.inr ⟨i, hi, by simp [kid, hk]⟩)
      · exact Or.inr ⟨i, hi, by simp [kid, hk]⟩
  have hA : A.card ≤ 3 * p + 1 := card_image_le.trans (card_range _).le
  have hB : B.card ≤ p := card_image_le.trans (card_range _).le
  have hC : C.card ≤ p := card_image_le.trans (card_range _).le
  have hD : D.card ≤ p := card_image_le.trans (card_range _).le
  have u1 := card_union_le (A ∪ B ∪ C) D
  have u2 := card_union_le (A ∪ B) C
  have u3 := card_union_le A B
  have := card_le_card hsub
  omega

/-- The incidences carried by `t` that can lie on arcs of a comparison graph: those of `T`
(a neighbor slot, a label in `[w]`, a direction) and those of `H` (a position at `t`, a neighbor
slot, a label in `[b]`, a direction). -/
abbrev Idx (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) (w b : ℕ) :=
  (Fin 3 × Fin w × Bool) ⊕ ({z // z ∈ posAt HT p t} × Fin 4 × Fin b × Bool)

/-- The three neighbors of `t` in `T`. -/
def nbT (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (t : Finset V) : Fin 3 → Finset V
  | 0 => IsHier.par HT t
  | 1 => kid leftT t true
  | 2 => kid leftT t false

open Classical in
/-- The four neighbor slots of a position `z` in `H`: its partner, its local in-neighbor, and its
left and right local out-neighbors (read from the local choice `c`). -/
noncomputable def nbH (c : Config V b) (z : Pos V) : Fin 4 → Pos V
  | 0 => z.partner
  | 1 => if h : ∃ a, c.loc a z then h.choose else z
  | 2 => if h : ∃ x, c.loc z x ∧ c.isLeft z x then h.choose else z
  | 3 => if h : ∃ x, c.loc z x ∧ ¬ c.isLeft z x then h.choose else z

/-- Decoding an index, given the local choice `c` at `t`. -/
noncomputable def dec (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (t : Finset V) (c : Config V b) : Idx HT p t w b → CV V w b
  | Sum.inl (s, i, d) => Sum.inl (t, nbT HT leftT t s, i, d)
  | Sum.inr (z, s, i, d) => Sum.inr (z.1, nbH c z.1 s, i, d)

/-- The vertices of a comparison graph that can lie on an arc: incidences of `T` and of `H`. -/
def RelV (HT : Finset (Finset V)) (χ : Config V b) : CV V w b → Prop
  | Sum.inl (a, o, _, _) => hArc HT a o ∨ hArc HT o a
  | Sum.inr (z, o, _, _) => χ.harc z o ∨ χ.harc o z

omit [NeZero b] [DecidableRel G.Adj] in
/-- Every arc of a comparison graph joins incidences. -/
lemma cmp_rel (ET : ClassEnc G HT leftT w) {χ : Config V b} {e : Bool} {ω ω' : CV V w b}
    {j : ℕ} (h : cmpGraph ET χ e ω ω' j) : RelV HT χ ω ∧ RelV HT χ ω' := by
  cases h with
  | inT hq =>
    cases hq with
    | up1 h => exact ⟨Or.inr h, Or.inl h⟩
    | dn1 h => exact ⟨Or.inl h, Or.inr h⟩
    | up2 h1 h2 => exact ⟨Or.inl h2, Or.inr h1⟩
    | dn2 h1 h2 => exact ⟨Or.inr h1, Or.inl h2⟩
    | tL h1 h2 _ _ _ => exact ⟨Or.inl h1, Or.inl h2⟩
    | tR h1 h2 _ _ _ => exact ⟨Or.inl h2, Or.inl h1⟩
  | inH hr =>
    cases hr with
    | up1 h => exact ⟨Or.inr h, Or.inl h⟩
    | dn1 h => exact ⟨Or.inl h, Or.inr h⟩
    | up2 h1 h2 => exact ⟨Or.inl h2, Or.inr h1⟩
    | dn2 h1 h2 => exact ⟨Or.inr h1, Or.inl h2⟩
    | tL h1 h2 _ _ _ => exact ⟨Or.inl h1, Or.inl h2⟩
    | tR h1 h2 _ _ _ => exact ⟨Or.inl h2, Or.inl h1⟩
  | cross _ h1 h2 => exact ⟨Or.inr h1, Or.inr h2⟩
  | back _ h1 h2 => exact ⟨Or.inr h2, Or.inr h1⟩

/-! ### Realizable states are determined by their codes -/

/-- No choices outside the node `t`. -/
def SuppAt (HT : Finset (Finset V)) (t : Finset V) (c : Config V b) : Prop :=
  ∀ z, z.host HT ≠ t → ¬ c.act z ∧ ¬ c.out z ∧ (∀ z', ¬ c.loc z z') ∧ (∀ z', ¬ c.isLeft z z') ∧
    c.φ z = (fun _ => id) ∧ c.M z = (fun _ _ => false) ∧ c.lab z = 0

omit [Nonempty V] in
lemma sel_single_supp (t : Finset V) (χ : Config V b) : SuppAt HT t (sel HT {t} fun _ => χ) := by
  intro z hz
  have hz' : z.host HT ∉ ({t} : Set (Finset V)) := hz
  obtain ⟨a1, a2, a3, a4⟩ := sel_out (f := fun _ => χ) hz'
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_⟩ <;> simp only [sel, ite_eq_right hz']

omit [Nonempty V] [NeZero b] in
lemma in_unique_at {c : Config V b} {t : Finset V} (hok : c.LocOK HT p t) {z a a' : Pos V}
    (hz : z.host HT = t) (hca : c.act z) (ha : c.loc a z) (ha' : c.loc a' z) : a = a' := by
  rcases Pos.isPort_or_isTgt z with hp | ht
  · have hpc := hok.port z hz hca hp
    by_cases hout : c.out z
    · obtain ⟨a₀, -, hu⟩ := (hpc.1 hout).1
      rw [hu a ha, hu a' ha']
    · exact absurd ha ((hpc.2 hout).2 a)
  · exact (hok.tgt z hz hca ht).1 a a' ha ha'

omit [Nonempty V] [NeZero b] in
lemma out_unique_at {c : Config V b} {t : Finset V} (hok : c.LocOK HT p t) {z x x' : Pos V}
    (hz : z.host HT = t) (hca : c.act z) (hx : c.loc z x) (hx' : c.loc z x')
    (hlr : c.isLeft z x ↔ c.isLeft z x') : x = x' := by
  rcases Pos.isPort_or_isTgt z with hp | ht
  · have hpc := hok.port z hz hca hp
    by_cases hout : c.out z
    · exact absurd hx ((hpc.1 hout).2 x)
    · obtain ⟨c₀, -, hu⟩ := (hpc.2 hout).1
      rw [hu x hx, hu x' hx']
  · rcases (hok.tgt z hz hca ht).2 with ⟨cL, cR, -, -, -, hall, hlL, hlR⟩ | ⟨h0, -⟩
    · rcases hall x hx with e1 | e1 <;> rcases hall x' hx' with e2 | e2
      · rw [e1, e2]
      · rw [e1, e2] at hlr; exact absurd (hlr.1 hlL) hlR
      · rw [e1, e2] at hlr; exact absurd (hlr.2 hlL) hlR
      · rw [e1, e2]
    · exact absurd hx (h0 x)

omit [Nonempty V] in
/-- A clean local choice at `t` is determined by its data at the valid positions at `t`. -/
lemma eq_of_posAt {t : Finset V} {c c' : Config V b} (hs : SuppAt HT t c) (hs' : SuppAt HT t c')
    (hc : c.Clean HT p) (hc' : c'.Clean HT p) (hok : c.LocOK HT p t) (hok' : c'.LocOK HT p t)
    (hact : ∀ z ∈ posAt HT p t, c.act z ↔ c'.act z)
    (hloc : ∀ z ∈ posAt HT p t, ∀ z' ∈ posAt HT p t, c.loc z z' ↔ c'.loc z z')
    (hout : ∀ z ∈ posAt HT p t, c.out z ↔ c'.out z)
    (hleft : ∀ z ∈ posAt HT p t, ∀ z' ∈ posAt HT p t, c.isLeft z z' ↔ c'.isLeft z z')
    (hφ : ∀ z ∈ posAt HT p t, ∀ z' ∈ posAt HT p t, c.φ z z' = c'.φ z z')
    (hM : ∀ z ∈ posAt HT p t, c.M z = c'.M z) (hlab : ∀ z ∈ posAt HT p t, c.lab z = c'.lab z) :
    c = c' := by
  have host_eq : ∀ {d : Config V b}, SuppAt HT t d → ∀ z, (d.act z ∨ d.out z ∨
      (∃ z', d.loc z z') ∨ ∃ z', d.isLeft z z') → z.host HT = t := by
    intro d hd z hz
    by_contra hne
    obtain ⟨a1, a2, a3, a4, -⟩ := hd z hne
    rcases hz with hz | hz | ⟨z', hz⟩ | ⟨z', hz⟩
    · exact a1 hz
    · exact a2 hz
    · exact a3 z' hz
    · exact a4 z' hz
  have act_mem : ∀ {d : Config V b}, SuppAt HT t d → d.LocOK HT p t → ∀ z, d.act z →
      z ∈ posAt HT p t := by
    intro d hd hk z hz
    have hzt := host_eq hd z (Or.inl hz)
    exact mem_posAt.2 ⟨hk.valid z hzt hz, hzt⟩
  have loc_mem : ∀ {d : Config V b}, SuppAt HT t d → d.LocOK HT p t → ∀ z z', d.loc z z' →
      z ∈ posAt HT p t ∧ z' ∈ posAt HT p t := by
    intro d hd hk z z' hz
    have hzt := host_eq hd z (Or.inr (Or.inr (Or.inl ⟨z', hz⟩)))
    obtain ⟨k1, k2, k3, -⟩ := hk.loc z z' hzt hz
    exact ⟨mem_posAt.2 ⟨hk.valid z hzt k1, hzt⟩, mem_posAt.2 ⟨hk.valid z' k3 k2, k3⟩⟩
  have out_mem : ∀ {d : Config V b}, SuppAt HT t d → d.Clean HT p → ∀ z, d.out z →
      z ∈ posAt HT p t := by
    intro d hd hk z hz
    exact mem_posAt.2 ⟨(hk z).1 hz, host_eq hd z (Or.inr (Or.inl hz))⟩
  have left_mem : ∀ {d : Config V b}, SuppAt HT t d → d.Clean HT p → ∀ z z', d.isLeft z z' →
      z ∈ posAt HT p t ∧ z' ∈ posAt HT p t := by
    intro d hd hk z z' hz
    have hzt := host_eq hd z (Or.inr (Or.inr (Or.inr ⟨z', hz⟩)))
    obtain ⟨k1, k2, k3⟩ := (hk z).2.1 z' hz
    exact ⟨mem_posAt.2 ⟨k1, hzt⟩, mem_posAt.2 ⟨k2, k3.trans hzt⟩⟩
  have φ_def : ∀ {d : Config V b}, SuppAt HT t d → d.Clean HT p → ∀ z z',
      ¬ (z ∈ posAt HT p t ∧ z' ∈ posAt HT p t) → d.φ z z' = id := by
    intro d hd hk z z' hzz
    by_cases hzt : z.host HT = t
    · refine (hk z).2.2.1 z' fun ⟨k1, k2, k3⟩ => hzz ⟨mem_posAt.2 ⟨k1, hzt⟩,
        mem_posAt.2 ⟨k2, k3.trans hzt⟩⟩
    · rw [(hd z hzt).2.2.2.2.1]
  have M_def : ∀ {d : Config V b}, SuppAt HT t d → d.Clean HT p → ∀ z, z ∉ posAt HT p t →
      d.M z = fun _ _ => false := by
    intro d hd hk z hz
    by_cases hzt : z.host HT = t
    · exact (hk z).2.2.2.1 fun hv => hz (mem_posAt.2 ⟨hv, hzt⟩)
    · exact (hd z hzt).2.2.2.2.2.1
  have lab_def : ∀ {d : Config V b}, SuppAt HT t d → d.Clean HT p → ∀ z, z ∉ posAt HT p t →
      d.lab z = 0 := by
    intro d hd hk z hz
    by_cases hzt : z.host HT = t
    · exact (hk z).2.2.2.2 fun hv => hz (mem_posAt.2 ⟨hv, hzt⟩)
    · exact (hd z hzt).2.2.2.2.2.2
  apply ext'
  · intro z
    by_cases hz : z ∈ posAt HT p t
    · exact hact z hz
    · exact iff_of_false (fun h => hz (act_mem hs hok z h)) (fun h => hz (act_mem hs' hok' z h))
  · intro z z'
    by_cases hz : z ∈ posAt HT p t ∧ z' ∈ posAt HT p t
    · exact hloc z hz.1 z' hz.2
    · exact iff_of_false (fun h => hz (loc_mem hs hok z z' h))
        (fun h => hz (loc_mem hs' hok' z z' h))
  · intro z
    by_cases hz : z ∈ posAt HT p t
    · exact hout z hz
    · exact iff_of_false (fun h => hz (out_mem hs hc z h)) (fun h => hz (out_mem hs' hc' z h))
  · intro z z'
    by_cases hz : z ∈ posAt HT p t ∧ z' ∈ posAt HT p t
    · exact hleft z hz.1 z' hz.2
    · exact iff_of_false (fun h => hz (left_mem hs hc z z' h))
        (fun h => hz (left_mem hs' hc' z z' h))
  · funext z z'
    by_cases hz : z ∈ posAt HT p t ∧ z' ∈ posAt HT p t
    · exact hφ z hz.1 z' hz.2
    · rw [φ_def hs hc z z' hz, φ_def hs' hc' z z' hz]
  · funext z
    by_cases hz : z ∈ posAt HT p t
    · exact hM z hz
    · rw [M_def hs hc z hz, M_def hs' hc' z hz]
  · funext z
    by_cases hz : z ∈ posAt HT p t
    · exact hlab z hz
    · rw [lab_def hs hc z hz, lab_def hs' hc' z hz]

section Real

variable {t : Finset V} {χ : Config V b} (h : MergeHyp HT leftT p t χ)
include h

omit [Nonempty V] in
/-- Positions at `t` on arcs of `H` are active. -/
lemma MergeHyp.act_of_harc {z o : Pos V} (hz : z.host HT = t)
    (hzo : (sel HT (subT HT t) fun _ => χ).harc z o ∨ (sel HT (subT HT t) fun _ => χ).harc o z) :
    (sel HT (subT HT t) fun _ => χ).act z := by
  have hzt : z.host HT ∈ subT HT t := by rw [hz]; exact ⟨h.ht, subset_rfl⟩
  by_cases ho : o.host HT ∈ subT HT t
  · rcases hzo with hzo | hzo
    · exact (h.harc_act hzo hzt ho).1
    · exact (h.harc_act hzo ho hzt).2
  · have tid := h.tidy
    rcases hzo with ((hl | ⟨-, -, ha, -⟩) | (hl | ⟨-, -, ha, -⟩)) |
        ((hl | ⟨-, -, ha, -⟩) | (hl | ⟨-, -, ha, -⟩))
    · exact (tid.2 _ _ hl).1
    · exact ha
    · exact (tid.2 _ _ hl).1
    · exact absurd ha.1 ho
    · exact absurd (tid.2 _ _ hl).1.1 ho
    · exact absurd ha.1 ho
    · exact absurd (tid.2 _ _ hl).1.1 ho
    · exact ha

omit [Nonempty V] in
/-- The neighbors in `H` of a position at `t`: its partner and its local neighbors. -/
lemma MergeHyp.nb_cases {z o : Pos V} (hz : z.host HT = t)
    (hzo : (sel HT (subT HT t) fun _ => χ).harc z o ∨ (sel HT (subT HT t) fun _ => χ).harc o z) :
    o = z.partner ∨ (sel HT {t} fun _ => χ).loc o z ∨ (sel HT {t} fun _ => χ).loc z o := by
  have hloc : ∀ a c, (sel HT (subT HT t) fun _ => χ).loc a c → (a.host HT = t ∨ c.host HT = t) →
      (sel HT {t} fun _ => χ).loc a c := by
    intro a c hac hat
    obtain ⟨-, hca, hl⟩ := hac
    have ha : a.host HT = t := by
      rcases hat with hat | hat
      · exact hat
      · exact hca ▸ hat
    exact ⟨ha, hca, hl⟩
  rcases hzo with ((hl | ⟨-, e, -, -⟩) | (hl | ⟨-, e, -, -⟩)) |
      ((hl | ⟨-, e, -, -⟩) | (hl | ⟨-, e, -, -⟩))
  · exact Or.inr (Or.inr (hloc _ _ hl (Or.inl hz)))
  · exact Or.inl e
  · exact Or.inr (Or.inr (hloc _ _ hl (Or.inl hz)))
  · exact Or.inl (by rw [e, Pos.partner_partner])
  · exact Or.inr (Or.inl (hloc _ _ hl (Or.inr hz)))
  · exact Or.inl (by rw [e, Pos.partner_partner])
  · exact Or.inr (Or.inl (hloc _ _ hl (Or.inr hz)))
  · exact Or.inl e

omit [Nonempty V] in
lemma MergeHyp.locOK_single : (sel HT {t} fun _ => χ).LocOK HT p t :=
  locOK_transfer (sel_sameHost _ _) (sel_sameHost _ _)
    (agree_sel_sel (singleton_subT h.ht subset_rfl) subset_rfl) (h.loc t h.ht subset_rfl)

/-- Coverage: every incidence carried by `t` that lies on an arc is decoded from an index. -/
lemma MergeHyp.mem_range_dec {u : CV V w b} (hu : carC HT u = t)
    (hr : RelV HT (sel HT (subT HT t) fun _ => χ) u) :
    u ∈ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ)) := by
  set c := sel HT {t} fun _ => χ with hc
  have hok : c.LocOK HT p t := h.locOK_single
  cases u with
  | inl q =>
    obtain ⟨a, o, i, d⟩ := q
    have ha : a = t := hu
    rw [ha] at hr
    rcases hr with hr | hr
    · obtain ⟨-, -, -, hk⟩ := hArc_child h.hT h.hl hr
      rcases hk with hk | hk
      · exact ⟨Sum.inl (1, i, d), by simp [dec, nbT, kid, hk, ha]⟩
      · exact ⟨Sum.inl (2, i, d), by simp [dec, nbT, kid, hk, ha]⟩
    · obtain ⟨-, -, hpar⟩ := hr
      exact ⟨Sum.inl (0, i, d), by simp [dec, nbT, hpar, ha]⟩
  | inr r =>
    obtain ⟨z, o, i, d⟩ := r
    have hz : z.host HT = t := hu
    have hact := h.act_of_harc hz hr
    have hzP : z ∈ posAt HT p t := mem_posAt.2 ⟨h.tidy.1 z hact, hz⟩
    have hca : c.act z := ⟨hz, hact.2⟩
    rcases h.nb_cases hz hr with ho | hlo | hlo
    · exact ⟨Sum.inr (⟨z, hzP⟩, 0, i, d), by simp [dec, nbH, ho]⟩
    · have hex : ∃ a, c.loc a z := ⟨o, hlo⟩
      have hch : hex.choose = o := in_unique_at hok hz hca hex.choose_spec hlo
      exact ⟨Sum.inr (⟨z, hzP⟩, 1, i, d), by simp only [dec, nbH, dite_eq_left hex, hch]⟩
    · by_cases hlft : c.isLeft z o
      · have hex : ∃ x, c.loc z x ∧ c.isLeft z x := ⟨o, hlo, hlft⟩
        have hch : hex.choose = o := out_unique_at hok hz hca hex.choose_spec.1 hlo
          (iff_of_true hex.choose_spec.2 hlft)
        exact ⟨Sum.inr (⟨z, hzP⟩, 2, i, d), by simp only [dec, nbH, dite_eq_left hex, hch]⟩
      · have hex : ∃ x, c.loc z x ∧ ¬ c.isLeft z x := ⟨o, hlo, hlft⟩
        have hch : hex.choose = o := out_unique_at hok hz hca hex.choose_spec.1 hlo
          (iff_of_false hex.choose_spec.2 hlft)
        exact ⟨Sum.inr (⟨z, hzP⟩, 3, i, d), by simp only [dec, nbH, dite_eq_left hex, hch]⟩

omit [DecidableRel G.Adj] in
/-- Away from the decoded incidences, `Reach_{t,j}` is trivial. -/
lemma MergeHyp.reach_rule (ET : ClassEnc G HT leftT w) {u v : CV V w b}
    (huv : u ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ)) ∨
      v ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ))) (e : Bool) (j : ℕ) :
    (stateOf HT p ET t χ).reach e u v j ↔ (u = v ∧ j = 0 ∧ carC HT u = t) := by
  constructor
  · rintro ⟨hu, hv, hw⟩
    rcases huv with hu' | hv'
    · have hno : ∀ v' j', ¬ (MGraph.restrict (cmpGraph ET (sel HT (subT HT t) fun _ => χ) e)
          (Jt HT (carC HT) t)) u v' j' := by
        rintro v' j' ⟨-, -, harc⟩
        exact hu' (h.mem_range_dec hu (cmp_rel ET harc).1)
      have := MGraph.walk_eq_of_no_out hno hw
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2, hu⟩
    · have hno : ∀ u' j', ¬ (MGraph.restrict (cmpGraph ET (sel HT (subT HT t) fun _ => χ) e)
          (Jt HT (carC HT) t)) u' v j' := by
        rintro u' j' ⟨-, -, harc⟩
        exact hv' (h.mem_range_dec hv (cmp_rel ET harc).2)
      have := MGraph.walk_eq_of_no_in hno hw
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.symm, hu⟩
  · rintro ⟨rfl, rfl, hu⟩
    exact ⟨hu, hu, ReflTransGen.refl⟩

omit [DecidableRel G.Adj] in
/-- Away from the valid positions at `t`, the partition `𝒫_t` is trivial. -/
lemma MergeHyp.part_rule (ET : ClassEnc G HT leftT w) {z z' : Pos V}
    (hzz : z ∉ posAt HT p t ∨ z' ∉ posAt HT p t) :
    (stateOf HT p ET t χ).part z z' ↔ (z = z' ∧ z.host HT = t) := by
  have tid := h.tidy
  have hinact : ∀ y : Pos V, y.host HT = t → y ∉ posAt HT p t → ∀ o j,
      ¬ hG (sel HT (subT HT t) fun _ => χ) y o j ∧ ¬ hG (sel HT (subT HT t) fun _ => χ) o y j := by
    intro y hy hyP o j
    have hna : ¬ (sel HT (subT HT t) fun _ => χ).act y := fun ha =>
      hyP (mem_posAt.2 ⟨tid.1 y ha, hy⟩)
    exact ⟨fun ⟨_, hh⟩ => hna (h.act_of_harc hy hh),
      fun ⟨_, hh⟩ => hna (h.act_of_harc hy hh.symm)⟩
  constructor
  · rintro ⟨hz, hz', hw⟩
    rcases hzz with hzP | hzP
    · have hno : ∀ o j, ¬ ((hG (sel HT (subT HT t) fun _ => χ)).restrict
          (Jt HT (Pos.host HT) t)) z o j := fun o j ⟨_, _, hh⟩ => (hinact z hz hzP o j).1 hh
      have := MGraph.walk_eq_of_no_out hno hw
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, hz⟩
    · have hno : ∀ o j, ¬ ((hG (sel HT (subT HT t) fun _ => χ)).restrict
          (Jt HT (Pos.host HT) t)) o z' j := fun o j ⟨_, _, hh⟩ => (hinact z' hz' hzP o j).2 hh
      have := MGraph.walk_eq_of_no_in hno hw
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨hz, hz, ReflTransGen.refl⟩

end Real

/-! ### Codes and counting -/

/-- The finite data of a state at `t`: the local choice at the valid positions at `t`, the
partition `𝒫_t` on them, the two capped counts, and `Reach_{t,j}` on the decoded incidences. -/
abbrev Code (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) (w b : ℕ) :=
  ({z // z ∈ posAt HT p t} → Bool) × ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Bool) ×
  ({z // z ∈ posAt HT p t} → Bool) × ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Bool) ×
  ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Fin b → Fin b) ×
  ({z // z ∈ posAt HT p t} → Fin b → Fin b → Bool) × ({z // z ∈ posAt HT p t} → Fin b) ×
  ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Bool) × Fin 3 × Fin 3 ×
  (Bool → Idx HT p t w b → Idx HT p t w b → Fin 2 → Bool)

open Classical in
/-- The code of a state at `t`. -/
noncomputable def code (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (t : Finset V) (σ : St V w b) : Code HT p t w b :=
  (fun z => decide (σ.loc.act z.1), fun z z' => decide (σ.loc.loc z.1 z'.1),
    fun z => decide (σ.loc.out z.1), fun z z' => decide (σ.loc.isLeft z.1 z'.1),
    fun z z' => σ.loc.φ z.1 z'.1, fun z => σ.loc.M z.1, fun z => σ.loc.lab z.1,
    fun z z' => decide (σ.part z.1 z'.1), ⟨min σ.comps 2, by omega⟩, ⟨min σ.roots 2, by omega⟩,
    fun e α β j => decide (σ.reach e (dec HT leftT p t σ.loc α) (dec HT leftT p t σ.loc β) j.1))

/-- **Realizable states are determined by their codes.** -/
theorem code_injOn (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    Set.InjOn (code HT leftT p t) (Real (b := b) HT p ET t) := by
  classical
  rintro σ ⟨χ, hok, rfl⟩ σ' ⟨χ', hok', rfl⟩ hcode
  have h : MergeHyp HT leftT p t χ := ⟨hT, hl, ht, hok.loc, hok.cons⟩
  have h' : MergeHyp HT leftT p t χ' := ⟨hT, hl, ht, hok'.loc, hok'.cons⟩
  simp only [code, Prod.mk.injEq] at hcode
  obtain ⟨hA, hL, hO, hI, hΦ, hM, hB, hP, hC, hR, hRe⟩ := hcode
  have hcl : (sel HT {t} fun _ => χ).Clean HT p := fun z =>
    sel_cleanAt fun hz => cleanAt_of_sel (hok.clean z) (singleton_subT ht subset_rfl hz)
  have hcl' : (sel HT {t} fun _ => χ').Clean HT p := fun z =>
    sel_cleanAt fun hz => cleanAt_of_sel (hok'.clean z) (singleton_subT ht subset_rfl hz)
  have hloc : (sel HT {t} fun _ => χ) = sel HT {t} fun _ => χ' := by
    refine eq_of_posAt (sel_single_supp t χ) (sel_single_supp t χ') hcl hcl' h.locOK_single
      h'.locOK_single (fun z hz => ?_) (fun z hz z' hz' => ?_) (fun z hz => ?_)
      (fun z hz z' hz' => ?_) (fun z hz z' hz' => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · exact decide_eq_decide.1 (congrFun hA ⟨z, hz⟩)
    · exact decide_eq_decide.1 (congrFun (congrFun hL ⟨z, hz⟩) ⟨z', hz'⟩)
    · exact decide_eq_decide.1 (congrFun hO ⟨z, hz⟩)
    · exact decide_eq_decide.1 (congrFun (congrFun hI ⟨z, hz⟩) ⟨z', hz'⟩)
    · exact congrFun (congrFun hΦ ⟨z, hz⟩) ⟨z', hz'⟩
    · exact congrFun hM ⟨z, hz⟩
    · exact congrFun hB ⟨z, hz⟩
  refine St.ext' hloc (fun z z' => ?_) ?_ ?_ (fun e u v j => ?_)
  · by_cases hzz : z ∈ posAt HT p t ∧ z' ∈ posAt HT p t
    · exact decide_eq_decide.1 (congrFun (congrFun hP ⟨z, hzz.1⟩) ⟨z', hzz.2⟩)
    · have hzz' : z ∉ posAt HT p t ∨ z' ∉ posAt HT p t := by tauto
      rw [h.part_rule ET hzz', h'.part_rule ET hzz']
  · have e1 : (stateOf HT p ET t χ).comps ≤ 2 := min_le_left _ _
    have e2 : (stateOf HT p ET t χ').comps ≤ 2 := min_le_left _ _
    simp only [Fin.mk.injEq] at hC
    omega
  · have e1 : (stateOf HT p ET t χ).roots ≤ 2 := min_le_left _ _
    have e2 : (stateOf HT p ET t χ').roots ≤ 2 := min_le_left _ _
    simp only [Fin.mk.injEq] at hR
    omega
  · by_cases hj : j ≤ 1
    · by_cases huv : u ∈ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ)) ∧
          v ∈ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ))
      · obtain ⟨⟨α, rfl⟩, ⟨β, rfl⟩⟩ := huv
        have := congrFun (congrFun (congrFun (congrFun hRe e) α) β) ⟨j, by omega⟩
        have hl2 : (stateOf HT p ET t χ').loc = (stateOf HT p ET t χ).loc := hloc.symm
        rw [hl2] at this
        exact decide_eq_decide.1 this
      · have hu1 : u ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ)) ∨
            v ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ)) := by tauto
        have hu2 : u ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ')) ∨
            v ∉ Set.range (dec HT leftT p t (sel HT {t} fun _ => χ')) := by
          rw [← hloc]; exact hu1
        rw [h.reach_rule ET hu1, h'.reach_rule ET hu2]
    · have hno : ∀ χ₀ : Config V b, ¬ (stateOf HT p ET t χ₀).reach e u v j := by
        rintro χ₀ ⟨-, -, hw⟩
        exact hj (MGraph.walk_bound hw (by simp))
      exact iff_of_false (hno χ) (hno χ')

/-- The arithmetic of the count. -/
lemma code_exp_le {N R b w P : ℕ} (hP : 1 ≤ P) (hN : N ≤ 6 * P) (hR : R = 3 * (w * 2) + N * (4 * (b * 2))) :
    N + N * N + N + N * N + b * b * N * N + b * b * N + b * N + N * N + 4 + 4 * R * R ≤
      10000 * (P * (w + b + 1)) ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = P * (w + b + 1) := ⟨_, rfl⟩
  rw [← hX]
  have f1 : P ≤ X := by rw [hX]; nlinarith
  have f2 : b * P ≤ X := by rw [hX]; nlinarith
  have f3 : w * P ≤ X := by rw [hX]; nlinarith
  have f4 : 1 ≤ X := le_trans hP f1
  have hb : b ≤ X := le_trans (Nat.le_mul_of_pos_right b hP) f2
  have hw : w ≤ X := le_trans (Nat.le_mul_of_pos_right w hP) f3
  have g1 : N ≤ 6 * X := le_trans hN (by omega)
  have g2 : N * N ≤ 36 * (X * X) := by
    have := Nat.mul_le_mul g1 g1
    nlinarith
  have g3 : b * N ≤ 6 * X := by
    have := Nat.mul_le_mul_left b hN
    nlinarith
  have g4 : b * b * N * N ≤ 36 * (X * X) := by
    have := Nat.mul_le_mul g3 g3
    nlinarith
  have g5 : b * b * N ≤ 6 * (X * X) := by
    have := Nat.mul_le_mul hb g3
    nlinarith
  have g6 : R ≤ 48 * X := by
    rw [hR]
    have := Nat.mul_le_mul_left b hN
    nlinarith
  have g7 : R * R ≤ 2304 * (X * X) := by
    have := Nat.mul_le_mul g6 g6
    nlinarith
  have g8 : X ≤ X * X := by nlinarith
  nlinarith

omit [Nonempty V] [NeZero b] in
lemma card_code_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V) :
    Fintype.card (Code HT p t w b) ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  set N := (posAt HT p t).card with hN
  set R := 3 * (w * 2) + N * (4 * (b * 2)) with hR
  have hN6 : N ≤ 6 * (p + 1) := (card_posAt hT hl t).trans (by omega)
  have hcard : Fintype.card (Code HT p t w b) = 2 ^ N * (2 ^ N) ^ N * 2 ^ N * (2 ^ N) ^ N *
      ((b ^ b) ^ N) ^ N * ((2 ^ b) ^ b) ^ N * b ^ N * (2 ^ N) ^ N * (3 * 3) *
      (((2 ^ 2) ^ R) ^ R) ^ 2 := by
    simp only [Code, Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]
    rw [← hN, ← hR]
    ring
  have e4 : (((2 ^ 2) ^ R) ^ R) ^ 2 = 2 ^ (4 * R * R) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  calc Fintype.card (Code HT p t w b)
      ≤ 2 ^ N * (2 ^ N) ^ N * 2 ^ N * (2 ^ N) ^ N * (((2 ^ b) ^ b) ^ N) ^ N *
        ((2 ^ b) ^ b) ^ N * (2 ^ b) ^ N * (2 ^ N) ^ N * 2 ^ 4 * 2 ^ (4 * R * R) := by
        rw [hcard, e4]
        gcongr
        norm_num
    _ = 2 ^ (N + N * N + N + N * N + b * b * N * N + b * b * N + b * N + N * N + 4 +
        4 * R * R) := by ring
    _ ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (code_exp_le (by omega) hN6 hR)

/-- **The number of states (Proposition 6.3).**  At every node `t` of `T` there are at most
`2^{10000 ξ²}` realizable states, `ξ = (p + 1)(w + b + 1)`. -/
theorem real_ncard_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    (Real (b := b) HT p ET t).Finite ∧
      (Real (b := b) HT p ET t).ncard ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  have hinj := code_injOn (p := p) (b := b) hT hl ET ht
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  calc (Real (b := b) HT p ET t).ncard ≤ (Set.univ : Set (Code HT p t w b)).ncard :=
        Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hinj
    _ = Fintype.card (Code HT p t w b) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ _ := card_code_le hT hl t

/-- The tables of the dynamic programming have at most `2^{10000 ξ²}` entries. -/
theorem dpTab_ncard_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    (dpTab (b := b) HT leftT p ET t).Finite ∧
      (dpTab (b := b) HT leftT p ET t).ncard ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  rw [dpTab_eq ET hT hl t ht]
  exact real_ncard_le hT hl ET ht

end Config

/-- **The tables of the compression step (Theorem 1.2).**  In the step inserting `v` into a
layout of `G[S]` of width at most `k`, every table of the dynamic programming (with `b = k`,
`w = 2k`, `p = p(k, 2k)`) has at most `2^{12·10¹² k¹⁰}` entries, that is, `2^{O(k¹⁰)}`. -/
theorem step_table_ncard_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} [NeZero k] {S : Finset V} {H : Finset (Finset V)} {v : V}
    (hH : IsHier S H) (hv : v ∉ S)
    {leftT : Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}}}
    (hl : OrderedChildren (inputH H S v) leftT)
    (ET : ClassEnc (indG G (S ∪ {v})) (inputH H S v) leftT (2 * k))
    {t : Finset {x // x ∈ S ∪ {v}}} (ht : t ∈ inputH H S v) :
    (Config.dpTab (b := k) (inputH H S v) leftT (pBound k (2 * k)) ET t).Finite ∧
      (Config.dpTab (b := k) (inputH H S v) leftT (pBound k (2 * k)) ET t).ncard ≤
        2 ^ (12000000000000 * k ^ 10) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  obtain ⟨hfin, hcard⟩ := Config.dpTab_ncard_le (b := k) (p := pBound k (2 * k))
    (inputH_isHier hH hv) hl ET ht
  refine ⟨hfin, hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  have hp := pBound_le (r := 2 * k) hk
  have h1 : pBound k (2 * k) + 1 ≤ 8383 * k ^ 4 := by
    have hk3 : 2 * k + 1 ≤ 3 * k := by omega
    have h' : 2794 * (2 * k + 1) * k ^ 3 ≤ 2794 * (3 * k) * k ^ 3 := by gcongr
    have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e : 2794 * (3 * k) * k ^ 3 = 8382 * k ^ 4 := by ring
    omega
  have h2 : 2 * k + k + 1 ≤ 4 * k := by omega
  have h3 : (pBound k (2 * k) + 1) * (2 * k + k + 1) ≤ 33532 * k ^ 5 := by
    calc (pBound k (2 * k) + 1) * (2 * k + k + 1) ≤ (8383 * k ^ 4) * (4 * k) :=
          Nat.mul_le_mul h1 h2
      _ = 33532 * k ^ 5 := by ring
  calc 10000 * ((pBound k (2 * k) + 1) * (2 * k + k + 1)) ^ 2
      ≤ 10000 * (33532 * k ^ 5) ^ 2 := by gcongr
    _ = 11243950240000 * k ^ 10 := by ring
    _ ≤ 12000000000000 * k ^ 10 := by gcongr; norm_num

end CwApprox
