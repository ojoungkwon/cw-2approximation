import CwApprox.Search
import CwApprox.Count

/-!
# Locality of the port graph and the comparison graphs

`sel HT S f` keeps the choices at the nodes in `S`, taking those at `r` from `f r`; it is used
to restrict choices to a subtree, to a single node, and to glue local choices.  The arcs of `H`
and of the comparison graphs at a node depend only on the choices at that node and its
neighbours (`harc_congr`, `cmp_congr`), and every arc joins vertices carried by equal or adjacent
nodes of `T` (`cmp_local`, `hG_local`), so each graph splits along `T` as in Claim 6.7
(`treeSplit`).
-/

open Finset Relation

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}

namespace Config

open Classical in
/-- Keep the choices at the nodes in `S`, taking those at `r` from `f r`; there are no choices
(and default data) at the other nodes. -/
noncomputable def sel [NeZero b] (HT : Finset (Finset V)) (S : Set (Finset V))
    (f : Finset V → Config V b) : Config V b where
  act z := z.host HT ∈ S ∧ (f (z.host HT)).act z
  loc z z' := z.host HT ∈ S ∧ z'.host HT = z.host HT ∧ (f (z.host HT)).loc z z'
  out z := z.host HT ∈ S ∧ (f (z.host HT)).out z
  isLeft z z' := z.host HT ∈ S ∧ (f (z.host HT)).isLeft z z'
  φ z := if z.host HT ∈ S then (f (z.host HT)).φ z else fun _ => id
  M z := if z.host HT ∈ S then (f (z.host HT)).M z else fun _ _ => false
  lab z := if z.host HT ∈ S then (f (z.host HT)).lab z else 0

/-- Agreement of the choices at the nodes in `N`. -/
def AgreeOn (HT : Finset (Finset V)) (N : Set (Finset V)) (χ χ' : Config V b) : Prop :=
  ∀ z, z.host HT ∈ N → (χ.act z ↔ χ'.act z) ∧ (χ.out z ↔ χ'.out z) ∧
    (∀ z', χ.loc z z' ↔ χ'.loc z z') ∧ (∀ z', χ.isLeft z z' ↔ χ'.isLeft z z') ∧
    χ.φ z = χ'.φ z ∧ χ.M z = χ'.M z ∧ χ.lab z = χ'.lab z

/-- Active positions exist, and local arcs join active positions at the same node. -/
def Tidy (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) : Prop :=
  (∀ z, χ.act z → z.Valid HT p) ∧
  ∀ z z', χ.loc z z' → χ.act z ∧ χ.act z' ∧ z'.host HT = z.host HT

variable {HT : Finset (Finset V)} {p : ℕ}

lemma AgreeOn.symm {N : Set (Finset V)} {χ χ' : Config V b} (h : AgreeOn HT N χ χ') :
    AgreeOn HT N χ' χ := by
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h z hz
  exact ⟨h1.symm, h2.symm, fun z' => (h3 z').symm, fun z' => (h4 z').symm, h5.symm, h6.symm,
    h7.symm⟩

lemma AgreeOn.mono {N N' : Set (Finset V)} {χ χ' : Config V b} (h : AgreeOn HT N χ χ')
    (hN : N' ⊆ N) : AgreeOn HT N' χ χ' := fun z hz => h z (hN hz)

lemma AgreeOn.trans {N : Set (Finset V)} {χ χ' χ'' : Config V b} (h : AgreeOn HT N χ χ')
    (h' : AgreeOn HT N χ' χ'') : AgreeOn HT N χ χ'' := by
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h z hz
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h' z hz
  exact ⟨h1.trans k1, h2.trans k2, fun z' => (h3 z').trans (k3 z'),
    fun z' => (h4 z').trans (k4 z'), h5.trans k5, h6.trans k6, h7.trans k7⟩

/-- Inside `S`, `sel` agrees with the chosen configurations. -/
lemma sel_agree [NeZero b] {S N : Set (Finset V)} {f : Finset V → Config V b} {χ : Config V b}
    (hN : N ⊆ S) (hf : ∀ r ∈ N, AgreeOn HT {r} (f r) χ) (hT : ∀ z z', χ.loc z z' →
      z.host HT ∈ N → z'.host HT = z.host HT) :
    AgreeOn HT N (sel HT S f) χ := by
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf _ hz z rfl
  have hS := hN hz
  refine ⟨?_, ?_, fun z' => ?_, fun z' => ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => h1.1 h.2, fun h => ⟨hN hz, h1.2 h⟩⟩
  · exact ⟨fun h => h2.1 h.2, fun h => ⟨hN hz, h2.2 h⟩⟩
  · exact ⟨fun h => (h3 z').1 h.2.2, fun h => ⟨hN hz, hT z z' h hz, (h3 z').2 h⟩⟩
  · exact ⟨fun h => (h4 z').1 h.2, fun h => ⟨hN hz, (h4 z').2 h⟩⟩
  · simp only [sel, ite_eq_left hS]; exact h5
  · simp only [sel, ite_eq_left hS]; exact h6
  · simp only [sel, ite_eq_left hS]; exact h7

/-- Outside `S`, `sel` has no choices. -/
lemma sel_out [NeZero b] {S : Set (Finset V)} {f : Finset V → Config V b} {z : Pos V}
    (hz : z.host HT ∉ S) : ¬ (sel HT S f).act z ∧ ¬ (sel HT S f).out z ∧
      (∀ z', ¬ (sel HT S f).loc z z') ∧ ∀ z', ¬ (sel HT S f).isLeft z z' :=
  ⟨fun h => hz h.1, fun h => hz h.1, fun _ h => hz h.1, fun _ h => hz h.1⟩

/-- Two configurations without choices outside `S` agree outside `S`. -/
lemma agree_outside [NeZero b] {S S' : Set (Finset V)} {f f' : Finset V → Config V b}
    (N : Set (Finset V)) (hN : ∀ r ∈ N, r ∉ S ∧ r ∉ S') :
    ∀ z, z.host HT ∈ N → ((sel HT S f).act z ↔ (sel HT S' f').act z) ∧
      ((sel HT S f).out z ↔ (sel HT S' f').out z) ∧
      (∀ z', (sel HT S f).loc z z' ↔ (sel HT S' f').loc z z') ∧
      (∀ z', (sel HT S f).isLeft z z' ↔ (sel HT S' f').isLeft z z') := by
  intro z hz
  obtain ⟨h1, h2⟩ := hN _ hz
  obtain ⟨a1, a2, a3, a4⟩ := sel_out (f := f) h1
  obtain ⟨b1, b2, b3, b4⟩ := sel_out (f := f') h2
  exact ⟨iff_of_false a1 b1, iff_of_false a2 b2, fun z' => iff_of_false (a3 z') (b3 z'),
    fun z' => iff_of_false (a4 z') (b4 z')⟩

/-- The arcs of `H` between positions at nodes where two configurations agree. -/
lemma harc_congr {N : Set (Finset V)} {χ χ' : Config V b} (h : AgreeOn HT N χ χ') {a u : Pos V}
    (ha : a.host HT ∈ N) (hu : u.host HT ∈ N) : χ.harc a u ↔ χ'.harc a u := by
  obtain ⟨a1, a2, a3, -⟩ := h a ha
  obtain ⟨u1, u2, -, -⟩ := h u hu
  unfold harc outN inN
  rw [a3 u, a1, a2, u1, u2]

lemma host_hat (χ : Config V b) (x : V) : (χ.hat HT x).host HT = {x} := by
  unfold hat
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

lemma hat_congr {χ χ' : Config V b} {x : V} (h : AgreeOn HT {{x}} χ χ') :
    χ.hat HT x = χ'.hat HT x := by
  have hp : (fun z => z.host HT = {x} ∧ χ.LeafPos z) = (fun z => z.host HT = {x} ∧ χ'.LeafPos z) := by
    funext z
    apply propext
    constructor
    · rintro ⟨hz, ha, ht, h0⟩
      obtain ⟨h1, -, h3, -⟩ := h z hz
      exact ⟨hz, h1.1 ha, ht, fun c hc => h0 c ((h3 c).2 hc)⟩
    · rintro ⟨hz, ha, ht, h0⟩
      obtain ⟨h1, -, h3, -⟩ := h z hz
      exact ⟨hz, h1.2 ha, ht, fun c hc => h0 c ((h3 c).1 hc)⟩
  unfold hat
  rw [hp]

/-! ### Carriers and the splitting along `T` -/

/-- The vertices of the comparison graphs. -/
abbrev CV (V : Type*) (w b : ℕ) := (Finset V × Finset V × Fin w × Bool) ⊕ (Pos V × Pos V × Fin b × Bool)

/-- The node of `T` carrying a vertex of a comparison graph. -/
def carC (HT : Finset (Finset V)) {w : ℕ} : CV V w b → Finset V
  | Sum.inl q => q.1
  | Sum.inr r => r.1.host HT

/-- The undirected graph underlying `H`. -/
def hG (χ : Config V b) : MGraph (Pos V) := fun u v j => j = 0 ∧ (χ.harc u v ∨ χ.harc v u)

omit [Fintype V] [DecidableEq V] in
lemma hG_undirected (χ : Config V b) : MGraph.Undirected (hG χ) :=
  ⟨fun _ _ _ ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun _ _ _ h => h.1⟩

/-- Every arc joins vertices carried by equal or adjacent nodes of `T`. -/
def LocalArcs {Ω : Type*} (HT : Finset (Finset V)) (car : Ω → Finset V) (A : MGraph Ω) : Prop :=
  ∀ ω ω' j, A ω ω' j → car ω ∈ HT ∧ car ω' ∈ HT ∧
    (car ω = car ω' ∨ hArc HT (car ω) (car ω') ∨ hArc HT (car ω') (car ω))

/-- The child of `t` on the side `c`. -/
def kid (leftT : Finset V → Finset V) (t : Finset V) (c : Bool) : Finset V :=
  if c then leftT t else t \ leftT t

section Split

variable {Ω : Type*} (HT : Finset (Finset V)) (leftT : Finset V → Finset V)
  (car : Ω → Finset V) (t : Finset V)

/-- The vertices of `J_t`. -/
def Jt : Set Ω := {ω | car ω ∈ HT ∧ car ω ⊆ t}
/-- The vertices of `B_t`. -/
def Bt : Set Ω := {ω | car ω = t}
/-- The vertices of the child graphs. -/
def Jk (c : Bool) : Set Ω := {ω | 1 < t.card ∧ car ω ∈ HT ∧ car ω ⊆ kid leftT t c}
/-- The boundaries of the child graphs. -/
def Bk (c : Bool) : Set Ω := {ω | 1 < t.card ∧ car ω = kid leftT t c}

variable {HT leftT car t}

lemma kid_spec (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (ht : t ∈ HT)
    (hc : 1 < t.card) (c : Bool) : kid leftT t c ∈ HT ∧ kid leftT t c ⊂ t ∧ hArc HT t (kid leftT t c) := by
  cases c
  · exact ⟨(hl t ht hc).2.1, hl.right_ssubset ht hc, hArc_right hT hl ht hc⟩
  · exact ⟨(hl t ht hc).1, hl.left_ssubset ht hc, hArc_left hT hl ht hc⟩

omit [Fintype V] in
lemma kid_disj (_hl : OrderedChildren HT leftT) (_ht : t ∈ HT) (_hc : 1 < t.card) {c c' : Bool}
    (hne : c ≠ c') : Disjoint (kid leftT t c) (kid leftT t c') := by
  cases c <;> cases c' <;> simp_all [kid, disjoint_sdiff, disjoint_sdiff_self_left]

lemma kid_cover (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (ht : t ∈ HT)
    (hc : 1 < t.card) {r : Finset V} (hr : r ∈ HT) (hrt : r ⊂ t) : ∃ c, r ⊆ kid leftT t c := by
  rcases sub_child hT hl ht hc hr hrt with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- **The splitting of Claim 6.7.** -/
theorem treeSplit (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (ht : t ∈ HT)
    {A : MGraph Ω} (hA : LocalArcs HT car A) :
    MGraph.SplitHyp A (Jt HT car t) (Bt car t) (Jk HT leftT car t) (Bk leftT car t) where
  B₀_sub := fun ω h => ⟨by rw [show car ω = t from h]; exact ht, by rw [show car ω = t from h]⟩
  Jc_sub := fun c ω ⟨hc, h1, h2⟩ => ⟨h1, h2.trans (kid_spec hT hl ht hc c).2.1.1⟩
  Bc_sub := fun c ω ⟨hc, h1⟩ => ⟨hc, by rw [h1]; exact (kid_spec hT hl ht hc c).1,
    by rw [h1]⟩
  cover := by
    rintro ω ⟨h1, h2⟩
    by_cases he : car ω = t
    · exact Or.inl he
    · have hlt : car ω ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨h2, he⟩
      have hc : 1 < t.card := lt_of_le_of_lt (hT.card_pos h1) (card_lt_card hlt)
      obtain ⟨c, hc'⟩ := kid_cover hT hl ht hc h1 hlt
      exact Or.inr ⟨c, hc, h1, hc'⟩
  disj₀ := by
    rintro c ω ⟨hc, -, h2⟩ (h0 : car ω = t)
    rw [h0] at h2
    exact (kid_spec hT hl ht hc c).2.1.2 h2
  disj := by
    rintro c c' ω ⟨hc, h1, h2⟩ ⟨-, -, h3⟩
    by_contra hne
    obtain ⟨x, hx⟩ := hT.nonempty _ h1
    exact disjoint_left.1 (kid_disj hl ht hc hne) (h2 hx) (h3 hx)
  arc := by
    rintro ω ω' j hω ⟨h1, h2⟩ ⟨h1', h2'⟩
    obtain ⟨-, -, hadj⟩ := hA ω ω' j hω
    -- a node adjacent to `t` inside the subtree of `t` is a child of `t`
    have side : ∀ r, r ∈ HT → r ⊆ t → (r = t ∨ hArc HT t r ∨ hArc HT r t) →
        r = t ∨ ∃ c, 1 < t.card ∧ r = kid leftT t c := by
      intro r hr hrt hrr
      rcases hrr with e | e | e
      · exact Or.inl e
      · obtain ⟨-, hc, -, hk⟩ := hArc_child hT hl e
        right
        rcases hk with hk | hk
        · exact ⟨true, hc, hk⟩
        · exact ⟨false, hc, hk⟩
      · obtain ⟨-, hne, hp⟩ := e
        exact absurd (hp ▸ hT.ssubset_par ht hne) (fun h => h.2 hrt)
    by_cases ht1 : car ω = t
    · right
      refine ⟨Or.inl ht1, Or.inl ht1, ?_⟩
      rw [ht1] at hadj
      rcases side _ h1' h2' (by rcases hadj with e | e | e
                                · exact Or.inl e.symm
                                · exact Or.inr (Or.inl e)
                                · exact Or.inr (Or.inr e)) with e | ⟨c, hc, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨c, hc, e⟩
    by_cases ht2 : car ω' = t
    · right
      refine ⟨Or.inr ht2, ?_, Or.inl ht2⟩
      rw [ht2] at hadj
      rcases side _ h1 h2 (by rcases hadj with e | e | e
                              · exact Or.inl e
                              · exact Or.inr (Or.inr e)
                              · exact Or.inr (Or.inl e)) with e | ⟨c, hc, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨c, hc, e⟩
    left
    have hlt : car ω ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨h2, ht1⟩
    have hlt' : car ω' ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨h2', ht2⟩
    have hc : 1 < t.card := lt_of_le_of_lt (hT.card_pos h1) (card_lt_card hlt)
    obtain ⟨c, hcc⟩ := kid_cover hT hl ht hc h1 hlt
    obtain ⟨c', hcc'⟩ := kid_cover hT hl ht hc h1' hlt'
    by_cases hcc'' : c = c'
    · subst hcc''
      exact ⟨c, ⟨hc, h1, hcc⟩, ⟨hc, h1', hcc'⟩⟩
    · exfalso
      have hd := kid_disj hl ht hc hcc''
      have hsub : car ω ⊆ car ω' ∨ car ω' ⊆ car ω := by
        rcases hadj with e | e | e
        · exact Or.inl e.le
        · exact Or.inr (e.2.2 ▸ (hT.ssubset_par e.1 e.2.1).1)
        · exact Or.inl (e.2.2 ▸ (hT.ssubset_par e.1 e.2.1).1)
      rcases hsub with hs | hs
      · obtain ⟨x, hx⟩ := hT.nonempty _ h1
        exact disjoint_left.1 hd (hcc hx) (hcc' (hs hx))
      · obtain ⟨x, hx⟩ := hT.nonempty _ h1'
        exact disjoint_left.1 hd (hcc (hs hx)) (hcc' hx)

end Split

lemma valid_host (hT : IsHier univ HT) {z : Pos V} (hz : z.Valid HT p) : z.host HT ∈ HT := by
  cases z with
  | tgt t i => exact hz.1
  | lo t i => exact hz.1
  | up t i => exact (hT.par_spec hz.1 hz.2.1).1

lemma harc_local (hT : IsHier univ HT) {χ : Config V b} (hχ : χ.Tidy HT p) {u v : Pos V}
    (h : χ.harc u v) : u.host HT ∈ HT ∧ v.host HT ∈ HT ∧
      (u.host HT = v.host HT ∨ hArc HT (u.host HT) (v.host HT) ∨ hArc HT (v.host HT) (u.host HT)) := by
  have cross : ∀ z : Pos V, z.Valid HT p → z.IsPort →
      z.host HT ∈ HT ∧ z.partner.host HT ∈ HT ∧
      (hArc HT (z.host HT) (z.partner.host HT) ∨ hArc HT (z.partner.host HT) (z.host HT)) := by
    intro z hz hp
    cases z with
    | tgt t i => exact absurd hp id
    | lo t i =>
      exact ⟨hz.1, (hT.par_spec hz.1 hz.2.1).1, Or.inr ⟨hz.1, hz.2.1, rfl⟩⟩
    | up t i =>
      exact ⟨(hT.par_spec hz.1 hz.2.1).1, hz.1, Or.inl ⟨hz.1, hz.2.1, rfl⟩⟩
  rcases h with (h | ⟨hp, rfl, ha, -⟩) | (h | ⟨hp, rfl, ha, -⟩)
  · obtain ⟨h1, -, h3⟩ := hχ.2 _ _ h
    exact ⟨valid_host hT (hχ.1 _ h1), h3 ▸ valid_host hT (hχ.1 _ h1), Or.inl h3.symm⟩
  · obtain ⟨k1, k2, k3⟩ := cross u (hχ.1 _ ha) hp
    exact ⟨k1, k2, Or.inr k3⟩
  · obtain ⟨h1, -, h3⟩ := hχ.2 _ _ h
    exact ⟨valid_host hT (hχ.1 _ h1), h3 ▸ valid_host hT (hχ.1 _ h1), Or.inl h3.symm⟩
  · obtain ⟨k1, k2, k3⟩ := cross v (hχ.1 _ ha) hp
    exact ⟨k2, k1, Or.inr (k3.symm)⟩

lemma hG_local (hT : IsHier univ HT) {χ : Config V b} (hχ : χ.Tidy HT p) :
    LocalArcs HT (Pos.host HT) (hG χ) := by
  rintro u v j ⟨-, h | h⟩
  · exact harc_local hT hχ h
  · obtain ⟨h1, h2, h3⟩ := harc_local hT hχ h
    exact ⟨h2, h1, by rcases h3 with e | e | e
                      · exact Or.inl e.symm
                      · exact Or.inr (Or.inr e)
                      · exact Or.inr (Or.inl e)⟩

section Cmp

variable {G : SimpleGraph V} [DecidableRel G.Adj] {leftT : Finset V → Finset V} {w : ℕ}
  [Nonempty V] (ET : ClassEnc G HT leftT w)

omit [Nonempty V] in
lemma hArc_mem {u v : Finset V} (hT : IsHier univ HT) (h : hArc HT u v) : u ∈ HT ∧ v ∈ HT := by
  obtain ⟨hv, hne, rfl⟩ := h
  exact ⟨(hT.par_spec hv hne).1, hv⟩

omit [DecidableRel G.Adj] in
lemma cmp_local (hT : IsHier univ HT) {χ : Config V b} (hχ : χ.Tidy HT p) (e : Bool) :
    LocalArcs HT (carC HT) (cmpGraph ET χ e) := by
  intro ω ω' j h
  cases h with
  | inT hq =>
    cases hq with
    | up1 h => exact ⟨(hArc_mem hT h).2, (hArc_mem hT h).1, Or.inr (Or.inr h)⟩
    | dn1 h => exact ⟨(hArc_mem hT h).1, (hArc_mem hT h).2, Or.inr (Or.inl h)⟩
    | up2 h _ => exact ⟨(hArc_mem hT h).2, (hArc_mem hT h).2, Or.inl rfl⟩
    | dn2 h _ => exact ⟨(hArc_mem hT h).2, (hArc_mem hT h).2, Or.inl rfl⟩
    | tL h _ _ _ _ => exact ⟨(hArc_mem hT h).1, (hArc_mem hT h).1, Or.inl rfl⟩
    | tR h _ _ _ _ => exact ⟨(hArc_mem hT h).1, (hArc_mem hT h).1, Or.inl rfl⟩
  | inH hr =>
    cases hr with
    | up1 h =>
      obtain ⟨h1, h2, h3⟩ := harc_local hT hχ h
      exact ⟨h2, h1, by rcases h3 with e | e | e
                        · exact Or.inl e.symm
                        · exact Or.inr (Or.inr e)
                        · exact Or.inr (Or.inl e)⟩
    | dn1 h => exact harc_local hT hχ h
    | up2 h _ => exact ⟨(harc_local hT hχ h).2.1, (harc_local hT hχ h).2.1, Or.inl rfl⟩
    | dn2 h _ => exact ⟨(harc_local hT hχ h).2.1, (harc_local hT hχ h).2.1, Or.inl rfl⟩
    | tL h _ _ _ _ => exact ⟨(harc_local hT hχ h).1, (harc_local hT hχ h).1, Or.inl rfl⟩
    | tR h _ _ _ _ => exact ⟨(harc_local hT hχ h).1, (harc_local hT hχ h).1, Or.inl rfl⟩
  | cross hx _ _ =>
    obtain ⟨y, rfl⟩ := hx
    refine ⟨hT.singleton_mem y (mem_univ y), ?_, Or.inl ?_⟩ <;>
      simp only [carC, host_hat, pick_singleton] <;> exact hT.singleton_mem y (mem_univ y)
  | back hx _ _ =>
    obtain ⟨y, rfl⟩ := hx
    refine ⟨?_, hT.singleton_mem y (mem_univ y), Or.inl ?_⟩ <;>
      simp only [carC, host_hat, pick_singleton] <;> exact hT.singleton_mem y (mem_univ y)

omit [DecidableRel G.Adj] in
/-- The arcs of a comparison graph at the nodes where the arcs of `H` and the stored data agree. -/
lemma cmp_congr (e : Bool) {χ₁ χ₂ : Config V b} {N : Set (Finset V)}
    (hh : ∀ u v, (u.host HT ∈ N ∨ v.host HT ∈ N) → (χ₁.harc u v ↔ χ₂.harc u v))
    (hd : ∀ z, z.host HT ∈ N → χ₁.φ z = χ₂.φ z ∧ χ₁.M z = χ₂.M z ∧
      (∀ z', χ₁.isLeft z z' ↔ χ₂.isLeft z z') ∧ χ₁.lab z = χ₂.lab z)
    (hhat : ∀ x, ({x} : Finset V) ∈ N → χ₁.hat HT x = χ₂.hat HT x)
    {ω ω' : CV V w b} {j : ℕ} (hN : carC HT ω ∈ N ∨ carC HT ω' ∈ N)
    (h : cmpGraph ET χ₁ e ω ω' j) : cmpGraph ET χ₂ e ω ω' j := by
  have hφ : ∀ u c, u.host HT ∈ N → χ₁.encH.φ u c = χ₂.encH.φ u c := by
    intro u c hu
    simp only [encH, (hd u hu).1]
  cases h with
  | inT hq => exact Carc.inT hq
  | inH hr =>
    apply Carc.inH
    cases hr with
    | @up1 u v i huv => exact Qarc.up1 ((hh u v hN.symm).1 huv)
    | @dn1 u v i huv => exact Qarc.dn1 ((hh u v hN).1 huv)
    | @up2 a u c i hau huc =>
      have hu : u.host HT ∈ N := by rcases hN with h | h <;> exact h
      rw [hφ u c hu]
      exact Qarc.up2 ((hh a u (Or.inr hu)).1 hau) ((hh u c (Or.inl hu)).1 huc)
    | @dn2 a u c i hau huc =>
      have hu : u.host HT ∈ N := by rcases hN with h | h <;> exact h
      rw [hφ u c hu]
      exact Qarc.dn2 ((hh a u (Or.inr hu)).1 hau) ((hh u c (Or.inl hu)).1 huc)
    | @tL u cL cR i j h1 h2 h3 h4 h5 =>
      have hu : u.host HT ∈ N := by rcases hN with h | h <;> exact h
      obtain ⟨-, hM, hL, -⟩ := hd u hu
      exact Qarc.tL ((hh u cL (Or.inl hu)).1 h1) ((hh u cR (Or.inl hu)).1 h2) ((hL cL).1 h3)
        (fun h => h4 ((hL cR).2 h)) (by simp only [encH] at h5 ⊢; rw [← hM]; exact h5)
    | @tR u cL cR i j h1 h2 h3 h4 h5 =>
      have hu : u.host HT ∈ N := by rcases hN with h | h <;> exact h
      obtain ⟨-, hM, hL, -⟩ := hd u hu
      exact Qarc.tR ((hh u cL (Or.inl hu)).1 h1) ((hh u cR (Or.inl hu)).1 h2) ((hL cL).1 h3)
        (fun h => h4 ((hL cR).2 h)) (by simp only [encH] at h5 ⊢; rw [← hM]; exact h5)
  | @cross X a a' hx ha ha' =>
    obtain ⟨y, rfl⟩ := hx
    have hyN : ({y} : Finset V) ∈ N := by
      rcases hN with h | h
      · exact h
      · simpa [carC, host_hat, pick_singleton] using h
    simp only [pick_singleton] at ha' ⊢
    have hh1 := hhat y hyN
    have hl := (hd (χ₂.hat HT y) (by rw [host_hat]; exact hyN)).2.2.2
    rw [hh1] at ha' ⊢
    simp only [encH] at hl ⊢
    rw [hl]
    have := Carc.cross (arc₁ := hArc HT) (E₁ := encOf leftT ET) (arc₂ := χ₂.harc) (E₂ := χ₂.encH)
      (hat := fun X => χ₂.hat HT (pick X)) (e := e) (show LeafT ({y} : Finset V) from ⟨y, rfl⟩) ha
      (show χ₂.harc a' (χ₂.hat HT (pick {y})) by
        rw [pick_singleton]
        exact (hh a' _ (Or.inr (by rw [host_hat]; exact hyN))).1 ha')
    rw [pick_singleton] at this
    exact this
  | @back X a a' hx ha ha' =>
    obtain ⟨y, rfl⟩ := hx
    have hyN : ({y} : Finset V) ∈ N := by
      rcases hN with h | h
      · simpa [carC, host_hat, pick_singleton] using h
      · exact h
    simp only [pick_singleton] at ha' ⊢
    have hh1 := hhat y hyN
    have hl := (hd (χ₂.hat HT y) (by rw [host_hat]; exact hyN)).2.2.2
    rw [hh1] at ha' ⊢
    simp only [encH] at hl ⊢
    rw [hl]
    have := Carc.back (arc₁ := hArc HT) (E₁ := encOf leftT ET) (arc₂ := χ₂.harc) (E₂ := χ₂.encH)
      (hat := fun X => χ₂.hat HT (pick X)) (e := e) (show LeafT ({y} : Finset V) from ⟨y, rfl⟩) ha
      (show χ₂.harc a' (χ₂.hat HT (pick {y})) by
        rw [pick_singleton]
        exact (hh a' _ (Or.inr (by rw [host_hat]; exact hyN))).1 ha')
    rw [pick_singleton] at this
    exact this

end Cmp

end Config

end CwApprox
