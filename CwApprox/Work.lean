import CwApprox.DPCount

/-!
# The work of the dynamic programming and of the compression (the counting behind the running
times of Proposition 6.3 and Theorem 1.2)

At a node `t` the dynamic programming enumerates the local choices at `t` (`LocalChoices`: clean
choices at `t` satisfying the local conditions there; these are exactly the `c` in `Step`) and,
at an inner node, one entry of each child table.  Each such combination is merged by Claim 6.7
(`merge`, `MergeOK`).  `work t` is the number of these combinations.

* `dpTab_unfold`: the table at `t` consists of the merges of these combinations;
* `localChoices_ncard_le`: at most `2^{10000 ξ²}` local choices at a node (they are determined by
  their data at the valid positions at `t`, `eq_of_posAt`), `ξ = (p + 1)(w + b + 1)`;
* `work_le`: at most `2^{30000 ξ²}` combinations at a node;
* `total_work_le`: at most `(2n - 1) 2^{30000 ξ²}` combinations over the `2n - 1` nodes of `T`
  (`IsHier.card_add_one`);
* `stepWork_le`, `runWork_le`: the compression step inserting the `(i+1)`-st vertex enumerates at
  most `(2i + 1) 2^{34·10¹² k¹⁰}` combinations, and the whole procedure of Theorem 1.2 (`run`) at
  most `n² 2^{34·10¹² k¹⁰}`, that is, `2^{O(k¹⁰)} n²`.

Not counted here (no cost model): the time to merge one combination, which is polynomial in `ξ`
in the paper, and the constructions of the input encodings and of the final expression.
-/

open Finset

set_option synthInstance.maxSize 4096

namespace CwApprox

/-- A full binary tree with leaf set `S` has `2|S| - 1` nodes. -/
lemma IsHier.card_add_one {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {H : Finset (Finset V)} (h : IsHier S H) : H.card + 1 = 2 * S.card := by
  have key : ∀ L ∈ H, (H.filter (· ⊆ L)).card + 1 = 2 * L.card := by
    refine h.induction_on (fun v hv => ?_) (fun L hL L₁ h1 L₂ h2 hd hu ih1 ih2 => ?_)
    · have := h.sum_filter_subset_leaf (fun _ => 1) hv
      simp only [sum_const, smul_eq_mul, mul_one] at this
      rw [this, card_singleton]
    · have := h.sum_filter_subset_node (fun _ => 1) hL h1 h2 hd hu
      simp only [sum_const, smul_eq_mul, mul_one] at this
      rw [this, ← hu, card_union_of_disjoint hd]
      omega
  have hfil : H.filter (· ⊆ S) = H := filter_true_of_mem fun L hL => h.subset_top L hL
  have := key S h.top_mem
  rwa [hfil] at this

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

/-- The local choices enumerated at `t`: clean choices at `t` satisfying the local conditions
there (the `c` of `Step`). -/
def LocalChoices (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) : Set (Config V b) :=
  {c | c = (sel HT {t} fun _ => c) ∧ c.Clean HT p ∧ c.LocOK HT p t}

/-- The data of a local choice at the valid positions at `t`. -/
abbrev LocCode (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) (b : ℕ) :=
  ({z // z ∈ posAt HT p t} → Bool) × ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Bool) ×
  ({z // z ∈ posAt HT p t} → Bool) × ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Bool) ×
  ({z // z ∈ posAt HT p t} → {z // z ∈ posAt HT p t} → Fin b → Fin b) ×
  ({z // z ∈ posAt HT p t} → Fin b → Fin b → Bool) × ({z // z ∈ posAt HT p t} → Fin b)

open Classical in
/-- The code of a local choice at `t`. -/
noncomputable def locCode (HT : Finset (Finset V)) (p : ℕ) (t : Finset V) (c : Config V b) :
    LocCode HT p t b :=
  (fun z => decide (c.act z.1), fun z z' => decide (c.loc z.1 z'.1), fun z => decide (c.out z.1),
    fun z z' => decide (c.isLeft z.1 z'.1), fun z z' => c.φ z.1 z'.1, fun z => c.M z.1,
    fun z => c.lab z.1)

omit [Nonempty V] in
lemma locCode_injOn (t : Finset V) : Set.InjOn (locCode HT p t) (LocalChoices (b := b) HT p t) := by
  classical
  rintro c ⟨hc, hcl, hok⟩ c' ⟨hc', hcl', hok'⟩ hcode
  simp only [locCode, Prod.mk.injEq] at hcode
  obtain ⟨hA, hL, hO, hI, hΦ, hM, hB⟩ := hcode
  have hs : SuppAt HT t c := by rw [hc]; exact sel_single_supp t c
  have hs' : SuppAt HT t c' := by rw [hc']; exact sel_single_supp t c'
  exact eq_of_posAt hs hs' hcl hcl' hok hok'
    (fun z hz => decide_eq_decide.1 (congrFun hA ⟨z, hz⟩))
    (fun z hz z' hz' => decide_eq_decide.1 (congrFun (congrFun hL ⟨z, hz⟩) ⟨z', hz'⟩))
    (fun z hz => decide_eq_decide.1 (congrFun hO ⟨z, hz⟩))
    (fun z hz z' hz' => decide_eq_decide.1 (congrFun (congrFun hI ⟨z, hz⟩) ⟨z', hz'⟩))
    (fun z hz z' hz' => congrFun (congrFun hΦ ⟨z, hz⟩) ⟨z', hz'⟩)
    (fun z hz => congrFun hM ⟨z, hz⟩) (fun z hz => congrFun hB ⟨z, hz⟩)

omit [Nonempty V] [NeZero b] in
lemma card_locCode_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT) (t : Finset V) :
    Fintype.card (LocCode HT p t b) ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  set N := (posAt HT p t).card with hN
  have hN6 : N ≤ 6 * (p + 1) := (card_posAt hT hl t).trans (by omega)
  have hcard : Fintype.card (LocCode HT p t b) = 2 ^ N * (2 ^ N) ^ N * 2 ^ N * (2 ^ N) ^ N *
      ((b ^ b) ^ N) ^ N * ((2 ^ b) ^ b) ^ N * b ^ N := by
    simp only [LocCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe]
    rw [← hN]
    ring
  have hb2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have hexp := code_exp_le (P := p + 1) (by omega) hN6 (R := 3 * (w * 2) + N * (4 * (b * 2))) rfl
  calc Fintype.card (LocCode HT p t b)
      ≤ 2 ^ N * (2 ^ N) ^ N * 2 ^ N * (2 ^ N) ^ N * (((2 ^ b) ^ b) ^ N) ^ N *
        ((2 ^ b) ^ b) ^ N * (2 ^ b) ^ N := by
        rw [hcard]
        gcongr
    _ = 2 ^ (N + N * N + N + N * N + b * b * N * N + b * b * N + b * N) := by ring
    _ ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (le_trans (by omega) hexp)

omit [Nonempty V] in
/-- At most `2^{10000 ξ²}` local choices at a node. -/
theorem localChoices_ncard_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (t : Finset V) :
    (LocalChoices (b := b) HT p t).Finite ∧
      (LocalChoices (b := b) HT p t).ncard ≤ 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  have hinj := locCode_injOn (HT := HT) (p := p) (b := b) t
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  calc (LocalChoices (b := b) HT p t).ncard ≤ (Set.univ : Set (LocCode HT p t b)).ncard :=
        Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hinj
    _ = Fintype.card (LocCode HT p t b) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ _ := card_locCode_le (w := w) hT hl t

omit [DecidableRel G.Adj] in
/-- The dynamic programming at `t` merges exactly the combinations counted by `work`: a local
choice at `t` and, at an inner node, an entry of each child table. -/
theorem dpTab_unfold (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    dpTab (b := b) HT leftT p ET t =
      {σ | ∃ c ∈ LocalChoices (b := b) HT p t, ∃ σs : Bool → St V w b,
        (1 < t.card → ∀ cc, σs cc ∈ dpTab (b := b) HT leftT p ET (kid leftT t cc)) ∧
        MergeOK HT leftT ET t c σs ∧ σ = merge HT leftT p ET t c σs} := by
  rw [dpTab]
  ext σ
  simp only [Step, LocalChoices, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, σs, h1, h2, h3, h4, h5, h6⟩
    refine ⟨c, ⟨h1, h2, h3⟩, σs, fun hc cc => ?_, h5, h6⟩
    have hlt : (kid leftT t cc).card < t.card := card_lt_card (kid_spec hT hl ht hc cc).2.1
    have := h4 hc cc
    rwa [dite_eq_left hlt] at this
  · rintro ⟨c, ⟨h1, h2, h3⟩, σs, h4, h5, h6⟩
    refine ⟨c, σs, h1, h2, h3, fun hc cc => ?_, h5, h6⟩
    have hlt : (kid leftT t cc).card < t.card := card_lt_card (kid_spec hT hl ht hc cc).2.1
    rw [dite_eq_left hlt]
    exact h4 hc cc

/-- The number of combinations the dynamic programming enumerates at `t`: a local choice at `t`
and, at an inner node, an entry of each child table. -/
noncomputable def work (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (ET : ClassEnc G HT leftT w) (t : Finset V) : ℕ :=
  (LocalChoices (b := b) HT p t).ncard *
    if 1 < t.card then (dpTab (b := b) HT leftT p ET (kid leftT t true)).ncard *
      (dpTab (b := b) HT leftT p ET (kid leftT t false)).ncard else 1

/-- At most `2^{30000 ξ²}` combinations at a node. -/
theorem work_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) {t : Finset V} (ht : t ∈ HT) :
    work (b := b) HT leftT p ET t ≤ 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  set B := 2 ^ (10000 * ((p + 1) * (w + b + 1)) ^ 2) with hB
  have hloc := (localChoices_ncard_le (b := b) (p := p) (w := w) hT hl t).2
  have h3 : 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) = B * (B * B) := by
    obtain ⟨X, hX⟩ : ∃ X, X = ((p + 1) * (w + b + 1)) ^ 2 := ⟨_, rfl⟩
    rw [hB, ← hX, ← pow_add, ← pow_add,
      show 10000 * X + (10000 * X + 10000 * X) = 30000 * X by ring]
  rw [h3]
  unfold work
  split_ifs with hc
  · have hk1 := (dpTab_ncard_le (b := b) (p := p) hT hl ET (kid_spec hT hl ht hc true).1).2
    have hk2 := (dpTab_ncard_le (b := b) (p := p) hT hl ET (kid_spec hT hl ht hc false).1).2
    exact Nat.mul_le_mul hloc (Nat.mul_le_mul hk1 hk2)
  · rw [mul_one]
    calc (LocalChoices (b := b) HT p t).ncard ≤ B := hloc
      _ ≤ B * (B * B) := Nat.le_mul_of_pos_right _ (by positivity)

/-- **The work of Proposition 6.3.**  Over all `2n - 1` nodes of `T`, the dynamic programming
enumerates at most `(2n - 1) 2^{30000 ξ²}` combinations. -/
theorem total_work_le (hT : IsHier univ HT) (hl : OrderedChildren HT leftT)
    (ET : ClassEnc G HT leftT w) :
    ∑ t ∈ HT, work (b := b) HT leftT p ET t ≤
      (2 * Fintype.card V - 1) * 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) := by
  have hcard : HT.card = 2 * Fintype.card V - 1 := by
    have := hT.card_add_one
    rw [card_univ] at this
    omega
  calc ∑ t ∈ HT, work (b := b) HT leftT p ET t
      ≤ ∑ _t ∈ HT, 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) :=
        sum_le_sum fun t ht => work_le hT hl ET ht
    _ = (2 * Fintype.card V - 1) * 2 ^ (30000 * ((p + 1) * (w + b + 1)) ^ 2) := by
        rw [sum_const, smul_eq_mul, hcard]

end Config

/-! ### The work of the compression -/

section Compress

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma xi_le {k : ℕ} (hk : 1 ≤ k) :
    (pBound k (2 * k) + 1) * (2 * k + k + 1) ≤ 33532 * k ^ 5 := by
  have hp := pBound_le (r := 2 * k) hk
  have h1 : pBound k (2 * k) + 1 ≤ 8383 * k ^ 4 := by
    have hk3 : 2 * k + 1 ≤ 3 * k := by omega
    have h' : 2794 * (2 * k + 1) * k ^ 3 ≤ 2794 * (3 * k) * k ^ 3 := by gcongr
    have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e : 2794 * (3 * k) * k ^ 3 = 8382 * k ^ 4 := by ring
    omega
  have h2 : 2 * k + k + 1 ≤ 4 * k := by omega
  calc (pBound k (2 * k) + 1) * (2 * k + k + 1) ≤ (8383 * k ^ 4) * (4 * k) :=
        Nat.mul_le_mul h1 h2
    _ = 33532 * k ^ 5 := by ring

lemma card_inputH_le {S : Finset V} {H : Finset (Finset V)} {v : V} (hH : IsHier S H)
    (hv : v ∉ S) : (inputH H S v).card ≤ 2 * S.card + 1 := by
  have h1 := (join_isHier hH hv).card_add_one
  rw [card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton] at h1
  exact card_image_le.trans (by omega)

variable (G) in
/-- The number of combinations enumerated by the dynamic programming at the step inserting `v`
into the layout `H` of `G[S]` (over all nodes of the input layout). -/
noncomputable def stepWork (k : ℕ) [NeZero k] (S : Finset V) (H : Finset (Finset V)) (v : V) :
    ℕ :=
  match stepEnc G k S H v with
  | some ET => ∑ t ∈ inputH H S v,
      Config.work (b := k) (inputH H S v) (stepOrder H S v) (pBound k (2 * k)) ET t
  | none => 0

/-- **The work of one compression step.**  Inserting a vertex into a layout of `G[S]` enumerates
at most `(2|S| + 1) 2^{34·10¹² k¹⁰}` combinations. -/
theorem stepWork_le {k : ℕ} [NeZero k] {S : Finset V} {H : Finset (Finset V)} {v : V}
    (hH : IsHier S H) (hv : v ∉ S) :
    stepWork G k S H v ≤ (2 * S.card + 1) * 2 ^ (34000000000000 * k ^ 10) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  unfold stepWork
  split
  · rename_i ET _
    have hord := stepOrder_spec hH hv
    have hexp : 30000 * ((pBound k (2 * k) + 1) * (2 * k + k + 1)) ^ 2 ≤
        34000000000000 * k ^ 10 := by
      calc 30000 * ((pBound k (2 * k) + 1) * (2 * k + k + 1)) ^ 2
          ≤ 30000 * (33532 * k ^ 5) ^ 2 :=
            Nat.mul_le_mul_left 30000 (Nat.pow_le_pow_left (xi_le hk) 2)
        _ = 33731850720000 * k ^ 10 := by ring
        _ ≤ 34000000000000 * k ^ 10 := by gcongr; norm_num
    calc ∑ t ∈ inputH H S v,
          Config.work (b := k) (inputH H S v) (stepOrder H S v) (pBound k (2 * k)) ET t
        ≤ ∑ _t ∈ inputH H S v, 2 ^ (34000000000000 * k ^ 10) := by
          refine sum_le_sum fun t ht => ?_
          exact (Config.work_le (inputH_isHier hH hv) hord ET ht).trans
            (Nat.pow_le_pow_right (by norm_num) hexp)
      _ = (inputH H S v).card * 2 ^ (34000000000000 * k ^ 10) := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * S.card + 1) * 2 ^ (34000000000000 * k ^ 10) :=
          Nat.mul_le_mul_right _ (card_inputH_le hH hv)
  · exact Nat.zero_le _

variable (G) in
open Classical in
/-- The work of the procedure from the layout `H` of `G[S]`, inserting the vertices of `rest`:
the same recursion as `runFrom`, adding up the work of the steps performed. -/
noncomputable def runFromWork (k : ℕ) [NeZero k] :
    Finset V → Finset (Finset V) → List V → ℕ
  | _, _, [] => 0
  | S, H, v :: rest => stepWork G k S H v +
    if StepAccepts G k S H v then
      runFromWork k (S ∪ {v})
        (Classical.epsilon fun H' => IsHier (S ∪ {v}) H' ∧ widthOn G (S ∪ {v}) H' ≤ k) rest
    else 0

variable (G) in
/-- The work of the algorithm of Theorem 1.2 (`run`): the number of combinations enumerated by
the dynamic programming over all steps. -/
noncomputable def runWork (k : ℕ) [NeZero k] : List V → ℕ
  | [] => 0
  | v :: rest => runFromWork G k {v} {{v}} rest

theorem runFromWork_le {k : ℕ} [NeZero k] :
    ∀ (rest : List V) (S : Finset V) (H : Finset (Finset V)), IsHier S H →
      widthOn G S H ≤ k → rest.Nodup → (∀ x ∈ rest, x ∉ S) →
      runFromWork G k S H rest ≤
        ((S.card + rest.length) ^ 2 - S.card ^ 2) * 2 ^ (34000000000000 * k ^ 10)
  | [], S, H, _, _, _, _ => by simp [runFromWork]
  | v :: rest, S, H, hH, hw, hnd, hdisj => by
    have hv : v ∉ S := hdisj v List.mem_cons_self
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    set B := 2 ^ (34000000000000 * k ^ 10) with hB
    have hstep : stepWork G k S H v ≤ (2 * S.card + 1) * B := stepWork_le hH hv
    have hcard : (S ∪ {v}).card = S.card + 1 := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton]
    have harith : 2 * S.card + 1 + ((S.card + 1 + rest.length) ^ 2 - (S.card + 1) ^ 2) =
        (S.card + (v :: rest).length) ^ 2 - S.card ^ 2 := by
      obtain ⟨X, hX⟩ : ∃ X, X = (S.card + 1 + rest.length) ^ 2 := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = S.card ^ 2 := ⟨_, rfl⟩
      have e1 : (S.card + 1) ^ 2 = Y + 2 * S.card + 1 := by rw [hY]; ring
      have e2 : (S.card + (v :: rest).length) ^ 2 = X := by
        rw [hX, List.length_cons]; ring
      have e3 : Y + 2 * S.card + 1 ≤ X := by
        rw [← e1, hX]
        exact Nat.pow_le_pow_left (by omega) 2
      rw [e1, e2, ← hX, ← hY]
      omega
    have hmono : (2 * S.card + 1) * B ≤ ((S.card + (v :: rest).length) ^ 2 - S.card ^ 2) * B := by
      rw [← harith]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    simp only [runFromWork]
    split_ifs with hacc
    · have hmw := (stepAccepts_iff hH hv hw).1 hacc
      have hex := (mwOn_le_iff (hH.S_nonempty.mono subset_union_left)).1 hmw
      have hε := Classical.epsilon_spec hex
      have ih := runFromWork_le rest (S ∪ {v}) _ hε.1 hε.2 hnd' (fun x hx hx' => by
        rcases mem_union.1 hx' with h | h
        · exact hdisj x (List.mem_cons_of_mem v hx) h
        · exact hvr (mem_singleton.1 h ▸ hx))
      rw [hcard] at ih
      calc _ ≤ (2 * S.card + 1) * B + ((S.card + 1 + rest.length) ^ 2 - (S.card + 1) ^ 2) * B :=
            Nat.add_le_add hstep ih
        _ = ((S.card + (v :: rest).length) ^ 2 - S.card ^ 2) * B := by
            rw [← add_mul, harith]
    · rw [add_zero]
      exact hstep.trans hmono

/-- **The work of Theorem 1.2.**  For any ordering of the `n` vertices, the algorithm `run`
enumerates at most `n² 2^{34·10¹² k¹⁰}` combinations in the dynamic programming over all steps,
that is, `2^{O(k¹⁰)} n²`. -/
theorem runWork_le [Nonempty V] {k : ℕ} [NeZero k] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    runWork G k vs ≤ Fintype.card V ^ 2 * 2 ^ (34000000000000 * k ^ 10) := by
  have hlen : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
    congr 1
    ext x
    simp [hall x]
  cases vs with
  | nil => exact absurd (hall (Classical.arbitrary V)) List.not_mem_nil
  | cons v rest =>
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
    have hw : widthOn G {v} {{v}} ≤ k := by
      rw [widthOn, sup_singleton]
      exact (outComplOn_self _).trans hk
    have hdisj : ∀ x ∈ rest, x ∉ ({v} : Finset V) := by
      intro x hx hxv
      rw [mem_singleton.1 hxv] at hx
      exact hvr hx
    have key0 := runFromWork_le (G := G) (k := k) rest {v} {{v}}
    have key := key0 (isHier_singleton v) hw hnd' hdisj
    rw [card_singleton] at key
    rw [List.length_cons] at hlen
    show runFromWork G k {v} {{v}} rest ≤ _
    refine key.trans (Nat.mul_le_mul_right _ ?_)
    rw [← hlen, add_comm rest.length 1]
    exact Nat.sub_le _ _

end Compress

end CwApprox
