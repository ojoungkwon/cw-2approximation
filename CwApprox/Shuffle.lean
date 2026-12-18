import CwApprox.StageOne
import CwApprox.PathReorder

/-!
# Section 5: reordering mixed paths (Lemmas 5.1 and 5.2)

We rebuild the layout from the leaves upwards.  At every non-root cluster with exactly one mixed
child (a node of a mixed path) we take the whole path below it, from its lower cluster `D`, and
reorder its side subtrees by `PR.path_reorder`.  The rebuilt trees keep the width, the number of
minimal `C`-mixed nodes for every `C` inside one side of the cut, and the one-sided factors, and
they cover `X` by few factors.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A *factor* of a layout: a cluster `u` (encoded with `v = ∅`) or a difference `u \ v` of a
cluster and a cluster strictly below it. -/
def IsFactor (H : Finset (Finset V)) (u v : Finset V) : Prop :=
  u ∈ H ∧ (v = ∅ ∨ (v ∈ H ∧ v ⊂ u))

/-- `X` is the union of at most `N` factors of `H`, each contained in `X`. -/
def FactorCover (H : Finset (Finset V)) (X : Finset V) (N : ℕ) : Prop :=
  ∃ P : Finset (Finset V × Finset V), P.card ≤ N ∧
    (∀ p ∈ P, IsFactor H p.1 p.2 ∧ p.1 \ p.2 ⊆ X) ∧ ∀ x ∈ X, ∃ p ∈ P, x ∈ p.1 \ p.2

omit [Fintype V] [DecidableEq V] in
lemma IsFactor.mono {H H' : Finset (Finset V)} (hHH' : H ⊆ H') {u v : Finset V}
    (h : IsFactor H u v) : IsFactor H' u v :=
  ⟨hHH' h.1, h.2.imp id fun h2 => ⟨hHH' h2.1, h2.2⟩⟩

omit [Fintype V] in
lemma FactorCover.mono {H : Finset (Finset V)} {X : Finset V} {N N' : ℕ}
    (h : FactorCover H X N) (hN : N ≤ N') : FactorCover H X N' := by
  obtain ⟨P, hP, h1, h2⟩ := h
  exact ⟨P, hP.trans hN, h1, h2⟩

/-! ### Chains: appending, and the join indicators along a reordered chain -/

omit [Fintype V] in
lemma chainH_append (H HD : Finset (Finset V)) (D : Finset V) (Fs : List (Finset V))
    (F : Finset V) :
    chainH H HD D (Fs ++ [F]) =
      IsHier.join (chainH H HD D Fs) (H.filter (· ⊆ F)) (D ∪ lunion Fs) F := by
  induction Fs generalizing HD D with
  | nil => simp [chainH]
  | cons G Fs ih =>
    simp only [List.cons_append, chainH]
    rw [ih]
    simp [union_assoc]

omit [Fintype V] in
lemma topInd_congr {C S S' F : Finset V} (h1 : S ∩ C = S' ∩ C) (h2 : (S \ C).Nonempty)
    (h3 : (S' \ C).Nonempty) : topInd C S F = topInd C S' F := by
  unfold topInd Mixed
  have e1 : (S ∪ F) ∩ C = (S' ∪ F) ∩ C := by
    rw [union_inter_distrib_right, union_inter_distrib_right, h1]
  have n1 : ((S ∪ F) \ C).Nonempty := h2.mono (sdiff_subset_sdiff subset_union_left subset_rfl)
  have n2 : ((S' ∪ F) \ C).Nonempty := h3.mono (sdiff_subset_sdiff subset_union_left subset_rfl)
  simp only [e1, h1, n1, n2, h2, h3, and_true]

omit [Fintype V] in
lemma topSum_congr {C : Finset V} : ∀ {S S' : Finset V} (Fs : List (Finset V)),
    S ∩ C = S' ∩ C → (S \ C).Nonempty → (S' \ C).Nonempty → topSum C S Fs = topSum C S' Fs
  | _, _, [], _, _, _ => rfl
  | S, S', F :: Fs, h1, h2, h3 => by
    simp only [topSum]
    rw [topInd_congr h1 h2 h3, topSum_congr (S := S ∪ F) (S' := S' ∪ F) Fs
      (by rw [union_inter_distrib_right, union_inter_distrib_right, h1])
      (h2.mono (sdiff_subset_sdiff subset_union_left subset_rfl))
      (h3.mono (sdiff_subset_sdiff subset_union_left subset_rfl))]

omit [Fintype V] in
lemma topSum_skip {C S F : Finset V} {Fs : List (Finset V)} (hF : Disjoint F C)
    (hS : (S \ C).Nonempty) : topSum C S (F :: Fs) = topSum C S Fs := by
  have e : (S ∪ F) ∩ C = S ∩ C := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hF, union_empty]
  simp only [topSum]
  have h0 : topInd C S F = 0 := by
    unfold topInd
    rw [ite_eq_right]
    rintro ⟨hm, hS', -⟩
    apply hS'
    unfold Mixed at hm ⊢
    rw [e] at hm
    exact ⟨hm.1, hS⟩
  rw [h0, zero_add, topSum_congr Fs e (hS.mono (sdiff_subset_sdiff subset_union_left subset_rfl))
    hS]

lemma topSum_filter {C : Finset V} : ∀ {S : Finset V} (Fs : List (Finset V)),
    (S \ C).Nonempty → topSum C S Fs = topSum C S (Fs.filter fun F => ¬ Disjoint F C)
  | _, [], _ => rfl
  | S, F :: Fs, hS => by
    by_cases hF : Disjoint F C
    · rw [topSum_skip hF hS, List.filter_cons_of_neg (by simpa using hF)]
      exact topSum_filter Fs hS
    · rw [List.filter_cons_of_pos (by simpa using hF)]
      simp only [topSum]
      rw [topSum_filter Fs (hS.mono (sdiff_subset_sdiff subset_union_left subset_rfl))]

/-- The join indicators along a chain depend only on the order of the side subtrees on each side
of the cut, for `C` inside one side. -/
lemma topSum_side {X C D : Finset V} {Fs Fs' : List (Finset V)} (hC : C ⊆ X ∨ C ⊆ Xᶜ)
    (hD : Mixed X D) (hside : ∀ F ∈ Fs', F ⊆ X ∨ F ⊆ Xᶜ) (hside' : ∀ F ∈ Fs, F ⊆ X ∨ F ⊆ Xᶜ)
    (hf : ∀ b : Bool, Fs'.filter (fun F => decide (F ⊆ X) = b) =
      Fs.filter (fun F => decide (F ⊆ X) = b)) :
    topSum C D Fs' = topSum C D Fs := by
  -- the side `b` of the cut containing `C`
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ F, (F ⊆ X ∨ F ⊆ Xᶜ) → ¬ Disjoint F C → decide (F ⊆ X) = b := by
    rcases hC with hC | hC
    · refine ⟨true, fun F hF hFC => ?_⟩
      rcases hF with hF | hF
      · simpa using hF
      · exfalso
        apply hFC
        rw [disjoint_left]
        intro x hxF hxC
        exact (mem_compl.1 (hF hxF)) (hC hxC)
    · refine ⟨false, fun F hF hFC => ?_⟩
      simp only [decide_eq_false_iff_not]
      intro hFX
      apply hFC
      rw [disjoint_left]
      intro x hxF hxC
      exact (mem_compl.1 (hC hxC)) (hFX hxF)
  have hDC : (D \ C).Nonempty := by
    rcases hC with hC | hC
    · obtain ⟨y, hy⟩ := hD.2
      rw [mem_sdiff] at hy
      exact ⟨y, mem_sdiff.2 ⟨hy.1, fun hyC => hy.2 (hC hyC)⟩⟩
    · obtain ⟨y, hy⟩ := hD.1
      rw [mem_inter] at hy
      exact ⟨y, mem_sdiff.2 ⟨hy.1, fun hyC => (mem_compl.1 (hC hyC)) hy.2⟩⟩
  have key : ∀ L : List (Finset V), (∀ F ∈ L, F ⊆ X ∨ F ⊆ Xᶜ) →
      L.filter (fun F => ¬ Disjoint F C) =
        (L.filter fun F => decide (F ⊆ X) = b).filter (fun F => ¬ Disjoint F C) := by
    intro L hL
    rw [List.filter_filter]
    apply List.filter_congr
    intro F hF
    by_cases hFC : Disjoint F C
    · simp [hFC]
    · simp [hFC, hb F (hL F hF) hFC]
  rw [topSum_filter Fs' hDC, topSum_filter Fs hDC, key Fs' hside, key Fs hside', hf b]

/-! ### Mixed paths -/

/-- A node of a mixed path: a non-root cluster with exactly one mixed child. -/
def Spine (H : Finset (Finset V)) (X L : Finset V) : Prop :=
  L ≠ univ ∧ ∃ L₁ ∈ H, ∃ L₂ ∈ H, Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L ∧ Mixed X L₁ ∧ ¬ Mixed X L₂

/-- The downward path from a path node `L`: lower cluster `D` and side subtrees `Fs`. -/
structure PathD (H : Finset (Finset V)) (X L D : Finset V) (Fs : List (Finset V)) : Prop where
  hD : D ∈ H
  mixD : Mixed X D
  notSp : ¬ Spine H X D
  ne : Fs ≠ []
  ok : ChainOK H D Fs
  side : ∀ F ∈ Fs, ¬ Mixed X F
  top : D ∪ lunion Fs = L
  eq : H.filter (· ⊆ L) = chainH H (H.filter (· ⊆ D)) D Fs

theorem path_data {H : Finset (Finset V)} {X : Finset V} (hH : IsHier univ H) :
    ∀ n, ∀ L ∈ H, L.card = n → Spine H X L → ∃ D Fs, PathD H X L D Fs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL hn hsp
  obtain ⟨hLu, L₁, h1, L₂, h2, hd, hu, hm1, hm2⟩ := hsp
  have hlt : L₁.card < n := hn ▸ card_lt_card (hu ▸ hH.ssubset_of_child_left h2 hd)
  have hjoin := hH.filter_subset_eq_join hL h1 h2 hd hu
  by_cases hsp1 : Spine H X L₁
  · obtain ⟨D, Fs, hP⟩ := ih _ hlt L₁ h1 rfl hsp1
    refine ⟨D, Fs ++ [L₂], hP.hD, hP.mixD, hP.notSp, by simp, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro F hF
      rcases List.mem_append.1 hF with hF | hF
      · exact hP.ok.mem F hF
      · rw [List.mem_singleton] at hF; rw [hF]; exact h2
    · rw [← List.cons_append, List.pairwise_append]
      refine ⟨hP.ok.disj, List.pairwise_singleton _ _, ?_⟩
      intro A hA B hB
      rw [List.mem_singleton] at hB
      subst hB
      have hA' : A ⊆ L₁ := by
        rw [← hP.top]
        rcases List.mem_cons.1 hA with rfl | hA
        · exact subset_union_left
        · exact (subset_lunion hA).trans subset_union_right
      exact disjoint_of_subset_left hA' hd
    · intro F hF
      rcases List.mem_append.1 hF with hF | hF
      · exact hP.side F hF
      · rw [List.mem_singleton] at hF; rw [hF]; exact hm2
    · rw [lunion_append, ← union_assoc, hP.top]
      simpa using hu
    · rw [hjoin, hP.eq, chainH_append, hP.top]
  · refine ⟨L₁, [L₂], h1, hm1, hsp1, by simp, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro F hF; rw [List.mem_singleton] at hF; rw [hF]; exact h2
    · simpa using hd
    · intro F hF; rw [List.mem_singleton] at hF; rw [hF]; exact hm2
    · simpa using hu
    · rw [hjoin]
      simp [chainH]

/-! ### Generic facts on chains -/

section ChainFacts

variable {H : Finset (Finset V)} {D : Finset V} {l : List (Finset V)}

omit [Fintype V] in
lemma lunion_take_subset (l : List (Finset V)) (q : ℕ) : lunion (l.take q) ⊆ lunion l :=
  lunion_subset fun _ hF => subset_lunion (List.mem_of_mem_take hF)

omit [Fintype V] in
lemma ChainOK.disj_take_drop (hc : ChainOK H D l) (q : ℕ) :
    Disjoint (D ∪ lunion (l.take q)) (lunion (l.drop q)) := by
  have hd := hc.disj
  rw [List.pairwise_cons] at hd
  obtain ⟨hD, hl⟩ := hd
  rw [← List.take_append_drop q l, List.pairwise_append] at hl
  obtain ⟨-, -, hcross⟩ := hl
  rw [disjoint_union_left]
  constructor
  · apply CwApprox.disjoint_lunion
    intro F hF
    exact hD F (List.mem_of_mem_drop hF)
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨A, hA, hxA⟩ := mem_lunion.1 hx
    obtain ⟨B, hB, hxB⟩ := mem_lunion.1 hx'
    exact disjoint_left.1 (hcross A hA B hB) hxA hxB

lemma ChainOK.diff (hc : ChainOK H D l) {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    (D ∪ lunion (l.take q₂)) \ (D ∪ lunion (l.take q₁)) =
      lunion ((l.drop q₁).take (q₂ - q₁)) := by
  have e : l.take q₂ = l.take q₁ ++ (l.drop q₁).take (q₂ - q₁) := by
    rw [← List.take_add]; congr 1; omega
  rw [e, lunion_append, ← union_assoc]
  apply union_sdiff_cancel_left
  exact disjoint_of_subset_right (lunion_take_subset _ _) (hc.disj_take_drop q₁)

lemma ChainOK.ssubset (hc : ChainOK H D l) (hne : ∀ F ∈ l, F.Nonempty) {q₁ q₂ : ℕ}
    (h : q₁ < q₂) (h2 : q₂ ≤ l.length) :
    D ∪ lunion (l.take q₁) ⊂ D ∪ lunion (l.take q₂) := by
  have hsub : D ∪ lunion (l.take q₁) ⊆ D ∪ lunion (l.take q₂) := by
    apply union_subset_union subset_rfl
    apply lunion_subset
    intro F hF
    apply subset_lunion
    have e : l.take q₁ = (l.take q₂).take q₁ := by rw [List.take_take, min_eq_left h.le]
    rw [e] at hF
    exact List.mem_of_mem_take hF
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => ?_⟩
  have hdiff := hc.diff h.le
  rw [he, sdiff_self] at hdiff
  have hlen : 0 < ((l.drop q₁).take (q₂ - q₁)).length := by simp; omega
  obtain ⟨F, hF⟩ := List.exists_mem_of_length_pos hlen
  obtain ⟨x, hx⟩ := hne F (List.mem_of_mem_drop (List.mem_of_mem_take hF))
  have : x ∈ lunion ((l.drop q₁).take (q₂ - q₁)) := mem_lunion.2 ⟨F, hF, hx⟩
  rw [← hdiff] at this
  exact notMem_empty x this

end ChainFacts

/-- The maximal one-sided runs of a list given as a concatenation of one-sided groups, as
position intervals. -/
lemma seg_cover (X : Finset V) : ∀ (gs : List (List (Finset V))), (∀ g ∈ gs, OneSide X g) →
    (∀ F ∈ gs.flatten, F.Nonempty) →
    ∃ Seg : Finset (ℕ × ℕ), Seg.card ≤ gs.length ∧
      (∀ s ∈ Seg, s.1 < s.2 ∧ s.2 ≤ gs.flatten.length ∧
        ∀ F ∈ (gs.flatten.drop s.1).take (s.2 - s.1), F ⊆ X) ∧
      (∀ F ∈ gs.flatten, F ⊆ X → ∃ s ∈ Seg, F ∈ (gs.flatten.drop s.1).take (s.2 - s.1))
  | [], _, _ => ⟨∅, by simp, by simp, by simp⟩
  | g :: gs, hside, hne => by
    obtain ⟨Seg, hcard, hmem, hcov⟩ := seg_cover X gs
      (fun g' hg' => hside g' (List.mem_cons_of_mem _ hg'))
      (fun F hF => hne F (by rw [List.flatten_cons]; exact List.mem_append_right _ hF))
    have hshift : ∀ a b : ℕ, ((g ++ gs.flatten).drop (a + g.length)).take
        (b + g.length - (a + g.length)) = (gs.flatten.drop a).take (b - a) := by
      intro a b
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show a + g.length - g.length = a by omega,
        show b + g.length - (a + g.length) = b - a by omega]
    set Seg' := Seg.image (fun s => (s.1 + g.length, s.2 + g.length)) with hSeg'
    have hcard' : Seg'.card ≤ gs.length := (card_image_le).trans hcard
    have hmem' : ∀ s ∈ Seg', s.1 < s.2 ∧ s.2 ≤ (g :: gs).flatten.length ∧
        ∀ F ∈ ((g :: gs).flatten.drop s.1).take (s.2 - s.1), F ⊆ X := by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
      obtain ⟨h1, h2, h3⟩ := hmem s' hs'
      refine ⟨by simp; omega, by rw [List.flatten_cons, List.length_append]; omega, ?_⟩
      intro F hF
      rw [List.flatten_cons, hshift] at hF
      exact h3 F hF
    have hcov' : ∀ F ∈ gs.flatten, F ⊆ X →
        ∃ s ∈ Seg', F ∈ ((g :: gs).flatten.drop s.1).take (s.2 - s.1) := by
      intro F hF hFX
      obtain ⟨s', hs', hFs⟩ := hcov F hF hFX
      refine ⟨(s'.1 + g.length, s'.2 + g.length), mem_image_of_mem _ hs', ?_⟩
      rw [List.flatten_cons, hshift]
      exact hFs
    by_cases hg : g ≠ [] ∧ ∀ F ∈ g, F ⊆ X
    · refine ⟨insert (0, g.length) Seg', (card_insert_le _ _).trans (by simp; omega), ?_, ?_⟩
      · intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · refine ⟨List.length_pos_of_ne_nil hg.1, by simp, ?_⟩
          intro F hF
          rw [List.flatten_cons, List.drop_zero, Nat.sub_zero, List.take_left' rfl] at hF
          exact hg.2 F hF
        · exact hmem' s hs
      · intro F hF hFX
        rw [List.flatten_cons] at hF
        rcases List.mem_append.1 hF with hF | hF
        · refine ⟨(0, g.length), mem_insert_self _ _, ?_⟩
          rw [List.flatten_cons, List.drop_zero, Nat.sub_zero, List.take_left' rfl]
          exact hF
        · obtain ⟨s, hs, hFs⟩ := hcov' F hF hFX
          exact ⟨s, mem_insert_of_mem hs, hFs⟩
    · refine ⟨Seg', hcard'.trans (by simp), hmem', ?_⟩
      intro F hF hFX
      rw [List.flatten_cons] at hF
      rcases List.mem_append.1 hF with hF | hF
      · exfalso
        have hgne : g ≠ [] := List.ne_nil_of_mem hF
        rcases hside g List.mem_cons_self with hX | hXc
        · exact hg ⟨hgne, hX⟩
        · obtain ⟨x, hx⟩ := hne F (by rw [List.flatten_cons]; exact List.mem_append_left _ hF)
          exact (mem_compl.1 (hXc F hF hx)) (hFX hx)
      · exact hcov' F hF hFX

/-! ### Facts on the downward path data -/

namespace PathD

variable {H : Finset (Finset V)} {X L D : Finset V} {Fs : List (Finset V)}
  (hp : PathD H X L D Fs)
include hp

lemma F_mem {F : Finset V} (hF : F ∈ Fs) : F ∈ H := hp.ok.mem F hF

lemma F_nonempty (hH : IsHier univ H) {F : Finset V} (hF : F ∈ Fs) : F.Nonempty :=
  hH.nonempty F (hp.F_mem hF)

lemma F_side {F : Finset V} (hF : F ∈ Fs) : F ⊆ X ∨ F ⊆ Xᶜ := by
  have h := hp.side F hF
  unfold Mixed at h
  by_cases h1 : (F ∩ X).Nonempty
  · left
    intro x hx
    by_contra hxX
    exact h ⟨h1, ⟨x, mem_sdiff.2 ⟨hx, hxX⟩⟩⟩
  · right
    intro x hx
    rw [mem_compl]
    intro hxX
    exact h1 ⟨x, mem_inter.2 ⟨hx, hxX⟩⟩

lemma cluster_mem (_hH : IsHier univ H) {p : ℕ} (hpm : p ≤ Fs.length) :
    D ∪ lunion (Fs.take p) ∈ H := by
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · simpa using hp.hD
  · have : D ∪ lunion (Fs.take p) ∈ chainH H (H.filter (· ⊆ D)) D Fs :=
      mem_chainH.2 (Or.inr (Or.inr ⟨p, hp1, hpm, rfl⟩))
    rw [← hp.eq] at this
    exact (mem_filter.1 this).1

lemma cluster_sub (p : ℕ) : D ∪ lunion (Fs.take p) ⊆ L := by
  rw [← hp.top]
  exact union_subset_union subset_rfl (lunion_take_subset _ _)

lemma cluster_top : D ∪ lunion (Fs.take Fs.length) = L := by
  rw [List.take_length]; exact hp.top

lemma cluster_mixed (p : ℕ) : Mixed X (D ∪ lunion (Fs.take p)) :=
  hp.mixD.mono subset_union_left

lemma mem_cases {c : Finset V} (hc : c ∈ H) (hcL : c ⊆ L) :
    c ⊆ D ∨ (∃ F ∈ Fs, c ⊆ F) ∨ ∃ p, 1 ≤ p ∧ p ≤ Fs.length ∧ c = D ∪ lunion (Fs.take p) := by
  have : c ∈ H.filter (· ⊆ L) := mem_filter.2 ⟨hc, hcL⟩
  rw [hp.eq, mem_chainH] at this
  rcases this with h | ⟨F, hF, -, hcF⟩ | h
  · exact Or.inl (mem_filter.1 h).2
  · exact Or.inr (Or.inl ⟨F, hF, hcF⟩)
  · exact Or.inr (Or.inr h)

lemma getD_mem {t : ℕ} (ht : t < Fs.length) : Fs.getD t ∅ ∈ Fs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

lemma succ {t : ℕ} (ht : t < Fs.length) :
    D ∪ lunion (Fs.take (t + 1)) = (D ∪ lunion (Fs.take t)) ∪ Fs.getD t ∅ ∧
      Disjoint (D ∪ lunion (Fs.take t)) (Fs.getD t ∅) := by
  have hg : Fs.getD t ∅ = Fs[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
  refine ⟨?_, ?_⟩
  · rw [← List.take_append_getElem ht, lunion_append, hg]
    simp [union_assoc]
  · apply disjoint_of_subset_right _ (hp.ok.disj_take_drop t)
    apply subset_lunion
    rw [List.drop_eq_getElem_cons ht, hg]
    exact List.mem_cons_self

lemma par_eq (hH : IsHier univ H) {t : ℕ} (ht : t < Fs.length) :
    IsHier.par H (D ∪ lunion (Fs.take t)) = D ∪ lunion (Fs.take (t + 1)) ∧
      IsHier.par H (D ∪ lunion (Fs.take t)) \ (D ∪ lunion (Fs.take t)) = Fs.getD t ∅ := by
  obtain ⟨e, hd⟩ := hp.succ ht
  have hpar := hH.par_child (hp.cluster_mem hH (by omega : t + 1 ≤ Fs.length))
    (hp.cluster_mem hH ht.le) (hp.F_mem (hp.getD_mem ht)) hd e.symm
  refine ⟨hpar, ?_⟩
  rw [hpar, e]
  exact union_sdiff_cancel_left hd

lemma ssub (hH : IsHier univ H) {t t' : ℕ} (h : t < t') (ht' : t' ≤ Fs.length) :
    D ∪ lunion (Fs.take t) ⊂ D ∪ lunion (Fs.take t') :=
  hp.ok.ssubset (fun _ hF => hp.F_nonempty hH hF) h ht'

lemma D_ssub (hH : IsHier univ H) : D ⊂ L := by
  have hlen : 0 < Fs.length := List.length_pos_of_ne_nil hp.ne
  have := hp.ssub hH hlen le_rfl
  rwa [List.take_zero, lunion_nil, union_empty, hp.cluster_top] at this

end PathD

/-! ### The invariants of the rebuilding -/

section Invariants

variable (G) (k : ℕ) (H : Finset (Finset V)) (X : Finset V)

/-- The edges of the extended mixed paths, given by their lower clusters. -/
def pathE : Finset (Finset V) :=
  H.filter fun c => Mixed X c ∧ c ≠ univ ∧ IsHier.par H c ≠ univ ∧
    ¬ Mixed X (IsHier.par H c \ c)

/-- The edges of `pathE` that change the record. -/
noncomputable def ercE : Finset (Finset V) :=
  (pathE H X).filter fun c => (recF G X c, recD G X c) ≠
    (recF G X (IsHier.par H c), recD G X (IsHier.par H c))

/-- Record changes below `L`. -/
noncomputable def RCb (L : Finset V) : ℕ := ((ercE G H X).filter (· ⊂ L)).card

/-- Bottom edges of paths below `L`. -/
def Bb (L : Finset V) : ℕ := ((bottoms H (pathE H X)).filter (· ⊂ L)).card

/-- Minimal mixed nodes inside `L`. -/
def hcL (L : Finset V) : ℕ := hcount (H.filter (· ⊆ L)) X

/-- The extra factor: the root's side subtree, or a cluster inside `X`. -/
def extra (L : Finset V) : ℕ :=
  if Mixed X L then (if L = univ then 1 else 0) else (if (L ∩ X).Nonempty then 1 else 0)

/-- The bound on the number of factors covering `X ∩ L`. -/
noncomputable def bnd (L : Finset V) : ℕ :=
  (4 * k + 3) * (RCb G H X L + 3 * Bb H X L) + hcL H X L + extra X L

/-- The invariant of the rebuilt tree `HL` on a cluster `L`. -/
def Inv (L : Finset V) (HL : Finset (Finset V)) : Prop :=
  IsHier L HL ∧ (∀ M ∈ HL, outCompl G M ≤ k) ∧
  (∀ C, (C ⊆ X ∨ C ⊆ Xᶜ) → hcount HL C = hcount (H.filter (· ⊆ L)) C) ∧
  (∀ u v, IsFactor H u v → u ⊆ L → (u \ v ⊆ X ∨ u \ v ⊆ Xᶜ) →
    ∃ u' v', IsFactor HL u' v' ∧ u' \ v' = u \ v) ∧
  (∀ w ∈ H, w ⊂ L → (L \ w ⊆ X ∨ L \ w ⊆ Xᶜ) → w ∈ HL) ∧
  FactorCover HL (X ∩ L) (bnd G k H X L)

/-- The count of path bottoms. -/
def BInv (L : Finset V) : Prop :=
  (Mixed X L → Bb H X L + 1 ≤ 2 * hcL H X L ∧
    (L ≠ univ → ¬ Spine H X L → Bb H X L + 2 ≤ 2 * hcL H X L)) ∧
  (¬ Mixed X L → Bb H X L = 0)

end Invariants

section Cases

variable {k : ℕ} {H : Finset (Finset V)} {X : Finset V}

lemma pathE_sub : pathE H X ⊆ H := filter_subset _ _

lemma mixed_of_pathE {c : Finset V} (hc : c ∈ pathE H X) : Mixed X c :=
  (mem_filter.1 hc).2.1

lemma bottoms_sub : bottoms H (pathE H X) ⊆ pathE H X := filter_subset _ _

lemma ercE_sub : ercE G H X ⊆ pathE H X := filter_subset _ _

lemma Bb_zero {L : Finset V} (hm : ¬ Mixed X L) : Bb H X L = 0 := by
  unfold Bb
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c hc hcL
  exact hm ((mixed_of_pathE (bottoms_sub hc)).mono hcL.1)

lemma hcL_zero {L : Finset V} (hm : ¬ Mixed X L) : hcL H X L = 0 := by
  unfold hcL
  apply hcount_eq_zero_of_forall
  intro M hM hMm
  exact hm (hMm.mono (mem_filter.1 hM).2)

lemma oneSide_not_mixed {S T : Finset V} (hT : T ⊆ X ∨ T ⊆ Xᶜ) (hST : S ⊆ T) : ¬ Mixed X S := by
  rcases hT with hT | hT
  · exact not_mixed_of_subset (hST.trans hT)
  · exact not_mixed_of_disjoint (disjoint_of_subset_left (hST.trans hT) disjoint_compl_left)

/-- The cardinality of the members of `E ⊆ H` strictly inside `L = L₁ ⊔ L₂`. -/
lemma card_filter_split (hH : IsHier univ H) {E : Finset (Finset V)} (hE : E ⊆ H)
    {L L₁ L₂ : Finset V} (h1 : L₁ ∈ H) (h2 : L₂ ∈ H) (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) :
    (E.filter (· ⊂ L)).card = (E.filter (· ⊂ L₁)).card + (E.filter (· ⊂ L₂)).card +
      (if L₁ ∈ E then 1 else 0) + (if L₂ ∈ E then 1 else 0) := by
  have := hH.sum_ssubset_split hE (fun _ => 1) h1 h2 hd hu
  simpa only [card_eq_sum_ones] using this

variable (hH : IsHier univ H) (hw : ∀ M ∈ H, outCompl G M ≤ k)
include hH hw

lemma case_nonmixed {L : Finset V} (hL : L ∈ H) (hm : ¬ Mixed X L) :
    Inv G k H X L (H.filter (· ⊆ L)) ∧ BInv H X L := by
  refine ⟨⟨hH.sub hL, fun M hM => hw M (mem_filter.1 hM).1, fun C _ => rfl, ?_, ?_, ?_⟩,
    fun h => absurd h hm, fun _ => Bb_zero hm⟩
  · intro u v hf huL _
    refine ⟨u, v, ⟨mem_filter.2 ⟨hf.1, huL⟩, hf.2.imp id fun h2 => ⟨mem_filter.2
      ⟨h2.1, h2.2.1.trans huL⟩, h2.2⟩⟩, rfl⟩
  · intro w hw' hwL _
    exact mem_filter.2 ⟨hw', hwL.1⟩
  · by_cases hLX : (L ∩ X).Nonempty
    · have hLsub : L ⊆ X := by
        intro x hx
        by_contra hxX
        exact hm ⟨hLX, ⟨x, mem_sdiff.2 ⟨hx, hxX⟩⟩⟩
      refine ⟨{(L, ∅)}, ?_, ?_, ?_⟩
      · unfold bnd extra
        rw [ite_eq_right hm, ite_eq_left hLX, card_singleton]
        omega
      · intro q hq
        rw [mem_singleton] at hq
        subst hq
        refine ⟨⟨mem_filter.2 ⟨hL, subset_rfl⟩, Or.inl rfl⟩, ?_⟩
        simp only [sdiff_empty]
        exact subset_inter hLsub subset_rfl
      · intro x hx
        exact ⟨(L, ∅), mem_singleton_self _, by simpa using (mem_inter.1 hx).2⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro x hx
      exact absurd ⟨x, by rw [inter_comm]; exact hx⟩ hLX

lemma case_join {L L₁ L₂ : Finset V} (hL : L ∈ H) (h1 : L₁ ∈ H) (h2 : L₂ ∈ H)
    (hd : Disjoint L₁ L₂) (hu : L₁ ∪ L₂ = L) (hm : Mixed X L) (hns : L = univ ∨ ¬ Spine H X L)
    {H₁ H₂ : Finset (Finset V)} (i1 : Inv G k H X L₁ H₁) (i2 : Inv G k H X L₂ H₂)
    (b1 : BInv H X L₁) (b2 : BInv H X L₂) :
    Inv G k H X L (IsHier.join H₁ H₂ L₁ L₂) ∧ BInv H X L := by
  obtain ⟨hH1, hw1, hc1, hf1, hr1, hcov1⟩ := i1
  obtain ⟨hH2, hw2, hc2, hf2, hr2, hcov2⟩ := i2
  have hJ1 : H₁ ⊆ IsHier.join H₁ H₂ L₁ L₂ := fun M hM => IsHier.mem_join.2 (Or.inr (Or.inl hM))
  have hJ2 : H₂ ⊆ IsHier.join H₁ H₂ L₁ L₂ := fun M hM => IsHier.mem_join.2 (Or.inr (Or.inr hM))
  have hLJ : L ∈ IsHier.join H₁ H₂ L₁ L₂ := IsHier.mem_join.2 (Or.inl hu.symm)
  have hsub1 : L₁ ⊂ L := hu ▸ hH.ssubset_of_child_left h2 hd
  have hsub2 : L₂ ⊂ L := hu ▸ hH.ssubset_of_child_right h1 hd
  have hL1u : L₁ ≠ univ := fun e => hsub1.2 (e ▸ subset_univ L)
  have hL2u : L₂ ≠ univ := fun e => hsub2.2 (e ▸ subset_univ L)
  -- spine situations are excluded
  have hspine : ∀ A B : Finset V, A ∈ H → B ∈ H → Disjoint A B → A ∪ B = L → Mixed X A →
      ¬ Mixed X B → L = univ := by
    intro A B hA hB hAB hABL hmA hmB
    rcases hns with hns | hns
    · exact hns
    · by_contra hLu
      exact hns ⟨hLu, A, hA, B, hB, hAB, hABL, hmA, hmB⟩
  have hn1 : L₁ ∉ pathE H X := by
    intro hE
    obtain ⟨-, hmx, -, hpu, hsib⟩ := mem_filter.1 hE
    rw [hH.par_child hL h1 h2 hd hu] at hpu hsib
    rw [← hu, union_sdiff_cancel_left hd] at hsib
    exact hpu (hspine L₁ L₂ h1 h2 hd hu hmx hsib)
  have hn2 : L₂ ∉ pathE H X := by
    intro hE
    obtain ⟨-, hmx, -, hpu, hsib⟩ := mem_filter.1 hE
    rw [hH.par_child_right hL h1 h2 hd hu] at hpu hsib
    rw [← hu, union_sdiff_cancel_right hd] at hsib
    exact hpu (hspine L₂ L₁ h2 h1 hd.symm (by rw [union_comm]; exact hu) hmx hsib)
  have eRC : RCb G H X L = RCb G H X L₁ + RCb G H X L₂ := by
    unfold RCb
    rw [card_filter_split hH ((ercE_sub).trans pathE_sub) h1 h2 hd hu,
      ite_eq_right (fun h => hn1 (ercE_sub h)), ite_eq_right (fun h => hn2 (ercE_sub h)), add_zero, add_zero]
  have eB : Bb H X L = Bb H X L₁ + Bb H X L₂ := by
    unfold Bb
    rw [card_filter_split hH ((bottoms_sub).trans pathE_sub) h1 h2 hd hu,
      ite_eq_right (fun h => hn1 (bottoms_sub h)), ite_eq_right (fun h => hn2 (bottoms_sub h)), add_zero,
      add_zero]
  have ehc : hcL H X L = hcL H X L₁ + hcL H X L₂ + topInd X L₁ L₂ := by
    unfold hcL
    rw [hH.filter_subset_eq_join hL h1 h2 hd hu, IsHier.hcount_join (hH.sub h1) (hH.sub h2) hd]
  -- property R4
  have hR4 : ∀ w ∈ H, w ⊂ L → (L \ w ⊆ X ∨ L \ w ⊆ Xᶜ) →
      w ∈ IsHier.join H₁ H₂ L₁ L₂ := by
    intro w hwH hwL hone
    rcases hH.subset_child h1 h2 hu hwH hwL with hw1' | hw2'
    · by_cases he : w = L₁
      · exact hJ1 (he ▸ hH1.top_mem)
      · apply hJ1
        apply hr1 w hwH (Finset.ssubset_iff_subset_ne.2 ⟨hw1', he⟩)
        have : L₁ \ w ⊆ L \ w := sdiff_subset_sdiff hsub1.1 subset_rfl
        rcases hone with h | h
        · exact Or.inl (this.trans h)
        · exact Or.inr (this.trans h)
    · by_cases he : w = L₂
      · exact hJ2 (he ▸ hH2.top_mem)
      · apply hJ2
        apply hr2 w hwH (Finset.ssubset_iff_subset_ne.2 ⟨hw2', he⟩)
        have : L₂ \ w ⊆ L \ w := sdiff_subset_sdiff hsub2.1 subset_rfl
        rcases hone with h | h
        · exact Or.inl (this.trans h)
        · exact Or.inr (this.trans h)
  -- the extra terms
  have hext : extra X L₁ + extra X L₂ ≤ topInd X L₁ L₂ + extra X L := by
    unfold extra topInd
    rw [hu, ite_eq_left hm]
    by_cases m1 : Mixed X L₁ <;> by_cases m2 : Mixed X L₂
    · simp [m1, m2, hL1u, hL2u]
    · have := hspine L₁ L₂ h1 h2 hd hu m1 m2
      simp only [m1, m2, hL1u, this, ite_true, ite_false]
      split_ifs <;> omega
    · have := hspine L₂ L₁ h2 h1 hd.symm (by rw [union_comm]; exact hu) m2 m1
      simp only [m1, m2, hL2u, this, ite_true, ite_false]
      split_ifs <;> omega
    · have hboth : ¬ ((L₁ ∩ X).Nonempty ∧ (L₂ ∩ X).Nonempty) := by
        rintro ⟨n1, n2⟩
        apply hm.2.ne_empty
        rw [sdiff_eq_empty_iff_subset, ← hu]
        apply union_subset
        · intro x hx; by_contra hxX; exact m1 ⟨n1, ⟨x, mem_sdiff.2 ⟨hx, hxX⟩⟩⟩
        · intro x hx; by_contra hxX; exact m2 ⟨n2, ⟨x, mem_sdiff.2 ⟨hx, hxX⟩⟩⟩
      simp only [m1, m2, hm, not_false_eq_true, and_self, ite_true, ite_false]
      split_ifs <;> tauto
  refine ⟨⟨hu ▸ IsHier.join_spec hH1 hH2 hd, ?_, ?_, ?_, hR4, ?_⟩, ?_, fun h => absurd hm h⟩
  · intro M hM
    rcases IsHier.mem_join.1 hM with rfl | hM | hM
    · rw [hu]; exact hw L hL
    · exact hw1 M hM
    · exact hw2 M hM
  · intro C hC
    rw [IsHier.hcount_join hH1 hH2 hd, hH.filter_subset_eq_join hL h1 h2 hd hu,
      IsHier.hcount_join (hH.sub h1) (hH.sub h2) hd, hc1 C hC, hc2 C hC]
  · intro u v hf huL hone
    by_cases he : u = L
    · subst he
      rcases hf.2 with rfl | ⟨hvH, hvu⟩
      · exact absurd hm (oneSide_not_mixed hone (by simp))
      · exact ⟨u, v, ⟨hLJ, Or.inr ⟨hR4 v hvH hvu hone, hvu⟩⟩, rfl⟩
    · rcases hH.subset_child h1 h2 hu hf.1 (Finset.ssubset_iff_subset_ne.2 ⟨huL, he⟩)
        with hu1 | hu2
      · obtain ⟨u', v', hf', he'⟩ := hf1 u v hf hu1 hone
        exact ⟨u', v', hf'.mono hJ1, he'⟩
      · obtain ⟨u', v', hf', he'⟩ := hf2 u v hf hu2 hone
        exact ⟨u', v', hf'.mono hJ2, he'⟩
  · obtain ⟨P1, hP1c, hP1f, hP1cov⟩ := hcov1
    obtain ⟨P2, hP2c, hP2f, hP2cov⟩ := hcov2
    refine ⟨P1 ∪ P2, ?_, ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      have : bnd G k H X L₁ + bnd G k H X L₂ ≤ bnd G k H X L := by
        unfold bnd
        rw [eRC, eB, ehc]
        nlinarith [hext]
      omega
    · intro q hq
      rcases mem_union.1 hq with hq | hq
      · obtain ⟨hfq, hsq⟩ := hP1f q hq
        exact ⟨hfq.mono hJ1, hsq.trans (inter_subset_inter subset_rfl hsub1.1)⟩
      · obtain ⟨hfq, hsq⟩ := hP2f q hq
        exact ⟨hfq.mono hJ2, hsq.trans (inter_subset_inter subset_rfl hsub2.1)⟩
    · intro x hx
      rw [mem_inter, ← hu, mem_union] at hx
      rcases hx with ⟨hxX, hx1 | hx2⟩
      · obtain ⟨q, hq, hxq⟩ := hP1cov x (mem_inter.2 ⟨hxX, hx1⟩)
        exact ⟨q, mem_union_left _ hq, hxq⟩
      · obtain ⟨q, hq, hxq⟩ := hP2cov x (mem_inter.2 ⟨hxX, hx2⟩)
        exact ⟨q, mem_union_right _ hq, hxq⟩
  · intro _
    rw [eB, ehc]
    unfold topInd
    rw [hu]
    by_cases m1 : Mixed X L₁ <;> by_cases m2 : Mixed X L₂
    · have c1 := (b1.1 m1).1
      have c2 := (b2.1 m2).1
      simp only [hm, m1, m2, not_true_eq_false, and_false, ite_false]
      constructor <;> intros <;> omega
    · have hLu := hspine L₁ L₂ h1 h2 hd hu m1 m2
      have c1 := (b1.1 m1).1
      have z2 := b2.2 m2
      have z2' := hcL_zero (H := H) m2
      simp only [hm, m1, m2, not_true_eq_false, false_and, and_false, ite_false]
      exact ⟨by omega, fun h => absurd hLu h⟩
    · have hLu := hspine L₂ L₁ h2 h1 hd.symm (by rw [union_comm]; exact hu) m2 m1
      have c2 := (b2.1 m2).1
      have z1 := b1.2 m1
      have z1' := hcL_zero (H := H) m1
      simp only [hm, m1, m2, not_true_eq_false, and_false, ite_false]
      exact ⟨by omega, fun h => absurd hLu h⟩
    · have z1 := b1.2 m1
      have z2 := b2.2 m2
      have z1' := hcL_zero (H := H) m1
      have z2' := hcL_zero (H := H) m2
      simp only [hm, m1, m2, not_false_eq_true, and_self, ite_true]
      constructor <;> intros <;> omega

end Cases

/-! ### Accounting along a path -/

omit [Fintype V] in
lemma topSum_zero_of_mixed {X : Finset V} : ∀ {S : Finset V} (Fs : List (Finset V)),
    Mixed X S → topSum X S Fs = 0
  | _, [], _ => rfl
  | S, F :: Fs, hS => by
    simp only [topSum]
    rw [topSum_zero_of_mixed Fs (hS.mono subset_union_left)]
    unfold topInd
    rw [ite_eq_right (fun h => h.2.1 hS)]

section Accounting

variable {k : ℕ} {H : Finset (Finset V)} {X L D : Finset V} {Fs : List (Finset V)}
  (hH : IsHier univ H) (hp : PathD H X L D Fs) (hLu : L ≠ univ)
include hH hp hLu

lemma PathD.ne_univ (p : ℕ) : D ∪ lunion (Fs.take p) ≠ univ := by
  intro e
  apply hLu
  exact subset_antisymm (subset_univ L) (e ▸ hp.cluster_sub p)

lemma PathD.mem_pathE {t : ℕ} (ht : t < Fs.length) : D ∪ lunion (Fs.take t) ∈ pathE H X := by
  obtain ⟨hpar, hsib⟩ := hp.par_eq hH ht
  refine mem_filter.2 ⟨hp.cluster_mem hH ht.le, hp.cluster_mixed t, hp.ne_univ hH hLu t, ?_, ?_⟩
  · rw [hpar]; exact hp.ne_univ hH hLu (t + 1)
  · rw [hsib]; exact hp.side _ (hp.getD_mem ht)

lemma PathD.hcL_eq : hcL H X L = hcL H X D := by
  unfold hcL
  rw [hp.eq, hcount_chainH hH (hH.sub hp.hD) hp.ok, topSum_zero_of_mixed Fs hp.mixD]
  have : (Fs.map fun F => hcount (H.filter (· ⊆ F)) X).sum = 0 := by
    rw [List.sum_eq_zero]
    intro n hn
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hn
    apply hcount_eq_zero_of_forall
    intro M hM hMm
    exact hp.side F hF (hMm.mono (mem_filter.1 hM).2)
  rw [this, add_zero, add_zero]

lemma PathD.Bb_eq : Bb H X L = Bb H X D + 1 := by
  have hDL := hp.D_ssub hH
  have hlen : 0 < Fs.length := List.length_pos_of_ne_nil hp.ne
  have hDE : D ∈ pathE H X := by
    have := hp.mem_pathE hH hLu hlen
    rwa [List.take_zero, lunion_nil, union_empty] at this
  have hDb : D ∈ bottoms H (pathE H X) := by
    refine mem_filter.2 ⟨hDE, fun e he hpe => ?_⟩
    obtain ⟨heH, hem, heu, hpu, hsib⟩ := mem_filter.1 he
    obtain ⟨hpH, hsH, hds, hun⟩ := hH.par_spec heH heu
    rw [hpe] at hpH hsH hds hun hsib
    exact hp.notSp ⟨fun h => hpu (hpe.trans h), e, heH, D \ e, hsH, hds, hun, hem, hsib⟩
  have hset : (bottoms H (pathE H X)).filter (· ⊂ L) =
      insert D ((bottoms H (pathE H X)).filter (· ⊂ D)) := by
    ext c
    rw [mem_insert, mem_filter, mem_filter]
    constructor
    · rintro ⟨hcb, hcL⟩
      have hcE := bottoms_sub hcb
      rcases hp.mem_cases (pathE_sub hcE) hcL.1 with hcD | ⟨F, hF, hcF⟩ | ⟨p, hp1, hpm, rfl⟩
      · by_cases he : c = D
        · exact Or.inl he
        · exact Or.inr ⟨hcb, Finset.ssubset_iff_subset_ne.2 ⟨hcD, he⟩⟩
      · exact absurd ((mixed_of_pathE hcE).mono hcF) (hp.side F hF)
      · exfalso
        have hpm' : p < Fs.length := by
          by_contra hge
          have : p = Fs.length := by omega
          rw [this, hp.cluster_top] at hcL
          exact lt_irrefl _ hcL
        have hE' := hp.mem_pathE hH hLu (show p - 1 < Fs.length by omega)
        have hpar := (hp.par_eq hH (show p - 1 < Fs.length by omega)).1
        rw [show p - 1 + 1 = p by omega] at hpar
        exact (mem_filter.1 hcb).2 _ hE' hpar
    · rintro (rfl | ⟨hcb, hcD⟩)
      · exact ⟨hDb, hDL⟩
      · exact ⟨hcb, Finset.ssubset_of_ssubset_of_subset hcD hDL.1⟩
  unfold Bb
  rw [hset, card_insert_of_notMem]
  rw [mem_filter]
  exact fun h => lt_irrefl _ h.2

lemma PathD.RCb_eq :
    RCb G H X L = RCb G H X D + (((⟨X, D, Fs⟩ : PR V)).RC G) := by
  set P : PR V := ⟨X, D, Fs⟩ with hP
  have hPm : P.m = Fs.length := rfl
  have hrc : ∀ t < Fs.length, (P.rc G t ↔ D ∪ lunion (Fs.take t) ∈ ercE G H X) := by
    intro t ht
    have e1 : P.π.pc t = D ∪ lunion (Fs.take t) := PR.pc_eq_lunion (P := P) (by omega)
    have e2 : P.π.pc (t + 1) = D ∪ lunion (Fs.take (t + 1)) := PR.pc_eq_lunion (P := P) (by omega)
    unfold PR.rc ercE
    rw [e1, e2, mem_filter, (hp.par_eq hH ht).1]
    simp only [hP]
    exact ⟨fun h => ⟨hp.mem_pathE hH hLu ht, h⟩, fun h => h.2⟩
  have hDL := hp.D_ssub hH
  have hset : (ercE G H X).filter (· ⊂ L) = (ercE G H X).filter (· ⊂ D) ∪
      ((range Fs.length).filter (P.rc G)).image (fun t => D ∪ lunion (Fs.take t)) := by
    ext c
    rw [mem_union, mem_filter, mem_filter, mem_image]
    constructor
    · rintro ⟨hcE, hcL⟩
      have hcP := ercE_sub hcE
      rcases hp.mem_cases (pathE_sub hcP) hcL.1 with hcD | ⟨F, hF, hcF⟩ | ⟨p, hp1, hpm, rfl⟩
      · by_cases he : c = D
        · subst he
          have hlen : 0 < Fs.length := List.length_pos_of_ne_nil hp.ne
          refine Or.inr ⟨0, mem_filter.2 ⟨mem_range.2 hlen, (hrc 0 hlen).2 ?_⟩, by simp⟩
          simpa using hcE
        · exact Or.inl ⟨hcE, Finset.ssubset_iff_subset_ne.2 ⟨hcD, he⟩⟩
      · exact absurd ((mixed_of_pathE hcP).mono hcF) (hp.side F hF)
      · have hpm' : p < Fs.length := by
          by_contra hge
          have : p = Fs.length := by omega
          rw [this, hp.cluster_top] at hcL
          exact lt_irrefl _ hcL
        exact Or.inr ⟨p, mem_filter.2 ⟨mem_range.2 hpm', (hrc p hpm').2 hcE⟩, rfl⟩
    · rintro (⟨hcE, hcD⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨hcE, Finset.ssubset_of_ssubset_of_subset hcD hDL.1⟩
      · obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
        rw [mem_range] at ht1
        refine ⟨(hrc t ht1).1 ht2, ?_⟩
        have := hp.ssub hH ht1 le_rfl
        rwa [hp.cluster_top] at this
  unfold RCb
  rw [hset, card_union_of_disjoint, card_image_of_injOn]
  · rfl
  · intro t ht t' ht' he
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht ht'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hp.ssub hH hlt ht'.1.le).ne he
    · exact (hp.ssub hH hlt ht.1.le).ne he.symm
  · rw [disjoint_left]
    intro c hc1 hc2
    obtain ⟨t, -, rfl⟩ := mem_image.1 hc2
    have := (mem_filter.1 hc1).2
    exact this.2 subset_union_left

end Accounting

/-! ### The path case of the rebuilding -/

lemma oneSide_of_sub {X : Finset V} {l : List (Finset V)} {T : Finset V}
    (hT : T ⊆ X ∨ T ⊆ Xᶜ) (hl : ∀ F ∈ l, F ⊆ T) : OneSide X l := by
  rcases hT with hT | hT
  · exact Or.inl fun F hF => (hl F hF).trans hT
  · exact Or.inr fun F hF => (hl F hF).trans hT

section PathCase

variable {k : ℕ} {H : Finset (Finset V)} {X : Finset V}
  (hH : IsHier univ H) (hw : ∀ M ∈ H, outCompl G M ≤ k)
include hH hw

lemma case_path {L D : Finset V} {Fs : List (Finset V)} (hsp : Spine H X L)
    (hp : PathD H X L D Fs) {HD : Finset (Finset V)} (iD : Inv G k H X D HD)
    (bD : BInv H X D) : ∃ HL, Inv G k H X L HL ∧ BInv H X L := by
  obtain ⟨hHD, hwD, hcD, hfD, hrD, hcovD⟩ := iD
  have hLu : L ≠ univ := hsp.1
  have hDL : D ⊂ L := hp.D_ssub hH
  have hDu : D ≠ univ := fun e => hDL.2 (e ▸ subset_univ L)
  have hmL : Mixed X L := hp.mixD.mono hDL.1
  have hPH : (⟨X, D, Fs⟩ : PR V).Hyp G k :=
    { ne := hp.ne
      nonempty := fun F hF => hp.F_nonempty hH hF
      side := fun F hF => hp.F_side hF
      width := fun T hT => by
        rw [PR.pc_eq_lunion hT]
        exact hw _ (hp.cluster_mem hH hT) }
  obtain ⟨Fs', hperm, hwid, hord, hpre, hsuf, hseg, gs, hgs, hglen, hgside⟩ :=
    PR.path_reorder hPH
  simp only at hperm hwid hord hpre hsuf hseg hgs hglen hgside
  have hFm : Fs'.length = Fs.length := hperm.length_eq
  have hokFs' : ChainOK H D Fs' := hp.ok.perm hperm.symm
  have hlu : lunion Fs' = lunion Fs := lunion_perm hperm
  have hFne' : ∀ F ∈ Fs', F.Nonempty := fun F hF => hp.F_nonempty hH (hperm.subset hF)
  have hDdisj : ∀ F ∈ Fs, Disjoint D F := by
    have hd := hp.ok.disj
    rw [List.pairwise_cons] at hd
    exact hd.1
  -- members of the new tree
  have hHL_D : HD ⊆ chainH H HD D Fs' := fun M hM => mem_chainH.2 (Or.inl hM)
  have hHL_F : ∀ F ∈ Fs, ∀ M ∈ H, M ⊆ F → M ∈ chainH H HD D Fs' := fun F hF M hM hMF =>
    mem_chainH.2 (Or.inr (Or.inl ⟨F, hperm.symm.subset hF, hM, hMF⟩))
  have hHL_S : ∀ p, 1 ≤ p → p ≤ Fs.length → D ∪ lunion (Fs'.take p) ∈ chainH H HD D Fs' :=
    fun p hp1 hpm => mem_chainH.2 (Or.inr (Or.inr ⟨p, hp1, by omega, rfl⟩))
  have hHL_S0 : ∀ p ≤ Fs.length, D ∪ lunion (Fs'.take p) ∈ chainH H HD D Fs' := by
    intro p hpm
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · simpa using hHL_D hHD.top_mem
    · exact hHL_S p hp1 hpm
  have hDone : ∀ T : Finset V, D ⊆ T → ¬ (T ⊆ X ∨ T ⊆ Xᶜ) := fun T hDT hT =>
    oneSide_not_mixed hT hDT hp.mixD
  -- R4
  have hR4 : ∀ w ∈ H, w ⊂ L → (L \ w ⊆ X ∨ L \ w ⊆ Xᶜ) → w ∈ chainH H HD D Fs' := by
    intro w hwH hwL hone
    rcases hp.mem_cases hwH hwL.1 with hwD | ⟨F, hF, hwF⟩ | ⟨p, hp1, hpm, rfl⟩
    · by_cases he : w = D
      · subst he; exact hHL_D hHD.top_mem
      · apply hHL_D
        apply hrD w hwH (Finset.ssubset_iff_subset_ne.2 ⟨hwD, he⟩)
        have : D \ w ⊆ L \ w := sdiff_subset_sdiff hDL.1 subset_rfl
        rcases hone with h | h
        · exact Or.inl (this.trans h)
        · exact Or.inr (this.trans h)
    · exfalso
      apply hDone (L \ w) _ hone
      intro x hx
      refine mem_sdiff.2 ⟨hDL.1 hx, fun hxw => ?_⟩
      exact disjoint_left.1 (hDdisj F hF) hx (hwF hxw)
    · have hpm' : p < Fs.length := by
        by_contra hge
        have : p = Fs.length := by omega
        rw [this, hp.cluster_top] at hwL
        exact lt_irrefl _ hwL
      have hdiff := hp.ok.diff (show p ≤ Fs.length by omega)
      rw [hp.cluster_top, List.take_of_length_le (l := Fs.drop p) (by simp)] at hdiff
      have hs : OneSide X (Fs.drop p) := by
        apply oneSide_of_sub hone
        intro F hF
        rw [hdiff]
        exact subset_lunion hF
      have hdrop := hsuf p hpm hs
      have htake : (Fs'.take p).Perm (Fs.take p) := by
        have h1 := hperm
        rw [← List.take_append_drop p Fs', ← List.take_append_drop p Fs, hdrop] at h1
        exact (List.perm_append_right_iff _).1 h1
      have := hHL_S p hp1 hpm
      rwa [lunion_perm htake] at this
  refine ⟨chainH H HD D Fs', ⟨?_, ?_, ?_, ?_, hR4, ?_⟩, ?_, fun h => absurd hmL h⟩
  · have := chainH_spec hH hHD hokFs'
    rwa [hlu, hp.top] at this
  · exact chainH_width (outCompl G) hwD (fun F _ M hM _ => hw M hM)
      (fun p hp1 hp2 => hwid p hp1 (by omega))
  · intro C hC
    rw [hcount_chainH hH hHD hokFs' C, hp.eq, hcount_chainH hH (hH.sub hp.hD) hp.ok C,
      hcD C hC, (hperm.map _).sum_eq,
      topSum_side hC hp.mixD (fun F hF => hp.F_side (hperm.subset hF)) (fun F hF => hp.F_side hF)
        hord]
  · intro u v hf huL hone
    rcases hp.mem_cases hf.1 huL with huD | ⟨F, hF, huF⟩ | ⟨i, hi1, him, rfl⟩
    · obtain ⟨u', v', hf', he⟩ := hfD u v hf huD hone
      exact ⟨u', v', hf'.mono hHL_D, he⟩
    · exact ⟨u, v, ⟨hHL_F F hF u hf.1 huF, hf.2.imp id fun h2 =>
        ⟨hHL_F F hF v h2.1 (h2.2.1.trans huF), h2.2⟩⟩, rfl⟩
    · rcases hf.2 with rfl | ⟨hvH, hvu⟩
      · exfalso
        exact hDone _ (by rw [sdiff_empty]; exact subset_union_left) hone
      -- the segment case
      have hsegcase : ∀ j, j < i → v = D ∪ lunion (Fs.take j) →
          ∃ u' v', IsFactor (chainH H HD D Fs') u' v' ∧
            u' \ v' = (D ∪ lunion (Fs.take i)) \ v := by
        intro j hji hvj
        subst hvj
        have hdiff := hp.ok.diff (show j ≤ i by omega)
        have hs : OneSide X ((Fs.drop j).take (i - j)) := by
          apply oneSide_of_sub hone
          intro F hF
          rw [hdiff]
          exact subset_lunion hF
        obtain ⟨q, hq, hqe⟩ := hseg j (i - j) (by omega) hs
        refine ⟨D ∪ lunion (Fs'.take (q + (i - j))), D ∪ lunion (Fs'.take q),
          ⟨hHL_S _ (by omega) (by omega), Or.inr ⟨hHL_S0 q (by omega),
            hokFs'.ssubset hFne' (by omega) (by omega)⟩⟩, ?_⟩
        rw [hokFs'.diff (by omega), hdiff, show q + (i - j) - q = i - j by omega, hqe]
      rcases hp.mem_cases hvH (hvu.1.trans (hp.cluster_sub i)) with hvD | ⟨F, hF, hvF⟩ |
        ⟨j, hj1, hjm, rfl⟩
      · by_cases he : v = D
        · exact hsegcase 0 (by omega) (by simp [he])
        · have hvD' : v ⊂ D := Finset.ssubset_iff_subset_ne.2 ⟨hvD, he⟩
          have hDv : D \ v ⊆ (D ∪ lunion (Fs.take i)) \ v :=
            sdiff_subset_sdiff subset_union_left subset_rfl
          have hvHD : v ∈ HD := hrD v hvH hvD' (by
            rcases hone with h | h
            · exact Or.inl (hDv.trans h)
            · exact Or.inr (hDv.trans h))
          have hs : OneSide X (Fs.take i) := by
            apply oneSide_of_sub hone
            intro F hF x hx
            have hFs : F ∈ Fs := List.mem_of_mem_take hF
            refine mem_sdiff.2 ⟨mem_union_right _ (mem_lunion.2 ⟨F, hF, hx⟩), fun hxv => ?_⟩
            exact disjoint_left.1 (hDdisj F hFs) (hvD hxv) hx
          have htk := hpre i him hs
          refine ⟨D ∪ lunion (Fs.take i), v, ⟨?_, Or.inr ⟨hHL_D hvHD, hvu⟩⟩, rfl⟩
          have := hHL_S i hi1 him
          rwa [htk] at this
      · exfalso
        apply hDone _ _ hone
        intro x hx
        refine mem_sdiff.2 ⟨mem_union_left _ hx, fun hxv => ?_⟩
        exact disjoint_left.1 (hDdisj F hF) hx (hvF hxv)
      · have hji : j < i := by
          by_contra hij
          push Not at hij
          apply hvu.2
          apply union_subset_union subset_rfl
          apply lunion_subset
          intro F hF
          apply subset_lunion
          have e : Fs.take i = (Fs.take j).take i := by rw [List.take_take, min_eq_left hij]
          rw [e] at hF
          exact List.mem_of_mem_take hF
        exact hsegcase j hji rfl
  · obtain ⟨PD, hPDc, hPDf, hPDcov⟩ := hcovD
    obtain ⟨Seg, hSc, hSmem, hScov⟩ := seg_cover X gs hgside
      (fun F hF => hFne' F (by rw [hgs]; exact hF))
    rw [← hgs] at hSmem hScov
    refine ⟨PD ∪ Seg.image (fun q => (D ∪ lunion (Fs'.take q.2), D ∪ lunion (Fs'.take q.1))),
      ?_, ?_, ?_⟩
    · have e1 := hp.RCb_eq (G := G) hH hLu
      have e2 := hp.Bb_eq hH hLu
      have e3 := hp.hcL_eq hH hLu
      have ex1 : extra X L = 0 := by unfold extra; rw [ite_eq_left hmL, ite_eq_right hLu]
      have ex2 : extra X D = 0 := by unfold extra; rw [ite_eq_left hp.mixD, ite_eq_right hDu]
      have hcard : (PD ∪ Seg.image (fun q => (D ∪ lunion (Fs'.take q.2),
          D ∪ lunion (Fs'.take q.1)))).card ≤ bnd G k H X D + (4 * k + 3) *
            ((⟨X, D, Fs⟩ : PR V).RC G + 2) :=
        (card_union_le _ _).trans (Nat.add_le_add hPDc (card_image_le.trans
          (hSc.trans hglen)))
      refine hcard.trans ?_
      unfold bnd
      rw [e1, e2, e3, ex1, ex2]
      nlinarith
    · intro q hq
      rcases mem_union.1 hq with hq | hq
      · obtain ⟨hfq, hsq⟩ := hPDf q hq
        exact ⟨hfq.mono hHL_D, hsq.trans (inter_subset_inter subset_rfl hDL.1)⟩
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
        obtain ⟨h1, h2, h3⟩ := hSmem s hs
        refine ⟨⟨hHL_S s.2 (by omega) (by omega), Or.inr ⟨hHL_S0 s.1 (by omega),
          hokFs'.ssubset hFne' h1 h2⟩⟩, ?_⟩
        simp only
        rw [hokFs'.diff h1.le]
        intro x hx
        obtain ⟨F, hF, hxF⟩ := mem_lunion.1 hx
        refine mem_inter.2 ⟨h3 F hF hxF, ?_⟩
        rw [← hp.top, ← hlu]
        exact mem_union_right _ (mem_lunion.2 ⟨F, List.mem_of_mem_drop
          (List.mem_of_mem_take hF), hxF⟩)
    · intro x hx
      obtain ⟨hxX, hxL⟩ := mem_inter.1 hx
      rw [← hp.top] at hxL
      rcases mem_union.1 hxL with hxD | hxF
      · obtain ⟨q, hq, hxq⟩ := hPDcov x (mem_inter.2 ⟨hxX, hxD⟩)
        exact ⟨q, mem_union_left _ hq, hxq⟩
      · obtain ⟨F, hF, hxF⟩ := mem_lunion.1 hxF
        have hF' : F ∈ Fs' := hperm.symm.subset hF
        have hFX : F ⊆ X := by
          rcases hp.F_side hF with h | h
          · exact h
          · exact absurd hxX (mem_compl.1 (h hxF))
        obtain ⟨s, hs, hFs⟩ := hScov F hF' hFX
        obtain ⟨h1, -, -⟩ := hSmem s hs
        refine ⟨_, mem_union_right _ (mem_image_of_mem _ hs), ?_⟩
        simp only
        rw [hokFs'.diff h1.le]
        exact mem_lunion.2 ⟨F, hFs, hxF⟩
  · intro _
    have e2 := hp.Bb_eq hH hLu
    have e3 := hp.hcL_eq hH hLu
    have hb := (bD.1 hp.mixD).2 hDu hp.notSp
    exact ⟨by omega, fun _ h => absurd hsp h⟩

end PathCase

/-! ### The rebuilding and the proof of Lemmas 5.1 and 5.2 -/

section Main

variable {k : ℕ} {H : Finset (Finset V)} {X : Finset V}
  (hH : IsHier univ H) (hw : ∀ M ∈ H, outCompl G M ≤ k)
include hH hw

theorem rebuild_all : ∀ n, ∀ L ∈ H, L.card = n → ∃ HL, Inv G k H X L HL ∧ BInv H X L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL hn
  by_cases hm : Mixed X L
  · by_cases hsp : Spine H X L
    · obtain ⟨D, Fs, hp⟩ := path_data hH L.card L hL rfl hsp
      have hlt : D.card < n := hn ▸ card_lt_card (hp.D_ssub hH)
      obtain ⟨HD, iD, bD⟩ := ih D.card hlt D hp.hD rfl
      exact case_path hH hw hsp hp iD bD
    · have hc : 1 < L.card := by
        obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hm
        rw [mem_inter] at hx
        rw [mem_sdiff] at hy
        have hxy : x ≠ y := fun e => hy.2 (e ▸ hx.2)
        exact one_lt_card.2 ⟨x, hx.1, y, hy.1, hxy⟩
      obtain ⟨L₁, h1, L₂, h2, hd, hu⟩ := hH.binary L hL hc
      have c1 : L₁.card < n := hn ▸ card_lt_card (hu ▸ hH.ssubset_of_child_left h2 hd)
      have c2 : L₂.card < n := hn ▸ card_lt_card (hu ▸ hH.ssubset_of_child_right h1 hd)
      obtain ⟨H₁, i1, b1⟩ := ih _ c1 L₁ h1 rfl
      obtain ⟨H₂, i2, b2⟩ := ih _ c2 L₂ h2 rfl
      exact ⟨_, case_join hH hw hL h1 h2 hd hu hm (Or.inr hsp) i1 i2 b1 b2⟩
  · exact ⟨_, case_nonmixed hH hw hL hm⟩

end Main

lemma recordBound_mono {k a r t t' : ℕ} (ha : a ≤ r) (ht : t ≤ t') :
    recordBound k a t ≤ recordBound k r t' := by
  unfold recordBound
  have := Nat.mul_le_mul_left k (show t + 2 * a ≤ t' + 2 * r by omega)
  omega

/-- **Lemmas 5.1 and 5.2**, together with the count of factors in the proof of Theorem 1.3:
the block shuffles on all `X`-mixed paths keep the width at most `k`, keep the number of
minimal `Y`-mixed nodes for every `Y` compatible with `X`, keep every factor lying on one side of
`X`, and after them `X` is the union of at most `c_{5.1}(k, r, 2h) + h + 1` factors. -/
theorem shuffle_step {k r h : ℕ} (U : Layout V) (hU : U.width G ≤ k) (X : Finset V)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hr : cutRank G X ≤ r)
    (hh : hcount U.clusters X ≤ h) :
    ∃ U' : Layout V, U'.width G ≤ k ∧
      (∀ Y, Compatible X Y → hcount U'.clusters Y = hcount U.clusters Y) ∧
      (∀ u v, IsFactor U.clusters u v → (u \ v ⊆ X ∨ u \ v ⊆ Xᶜ) →
        ∃ u' v', IsFactor U'.clusters u' v' ∧ u' \ v' = u \ v) ∧
      FactorCover U'.clusters X (blockBound k r (2 * h) + h + 1) := by
  have hH : IsHier univ U.clusters := U.isHier
  have hw : ∀ M ∈ U.clusters, outCompl G M ≤ k := fun M hM => (U.le_width G hM).trans hU
  obtain ⟨HL, ⟨hHL, hwL, hcL', hfL, -, hcovL⟩, bL⟩ :=
    rebuild_all (G := G) (X := X) hH hw _ univ hH.top_mem rfl
  have hfilt : U.clusters.filter (· ⊆ univ) = U.clusters :=
    filter_true_of_mem (fun _ _ => subset_univ _)
  have hmU : Mixed X univ := ⟨by rwa [univ_inter], by rwa [← compl_eq_univ_sdiff]⟩
  refine ⟨⟨HL, hHL⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.sup_le hwL
  · intro Y hY
    obtain ⟨C, hCY, hC⟩ := compatible_side hY
    have := hcL' C hC
    rw [hfilt] at this
    rcases hCY with rfl | rfl
    · exact this
    · rw [← hcount_compl HL Y, this, hcount_compl]
  · intro u v hf hone
    exact hfL u v hf (subset_univ u) hone
  · have hcov := hcovL
    rw [inter_univ] at hcov
    refine hcov.mono ?_
    -- the bound
    set E := pathE U.clusters X with hE
    have hnu : ∀ c ∈ E, c ⊂ univ := fun c hc =>
      Finset.ssubset_iff_subset_ne.2 ⟨subset_univ c, (mem_filter.1 hc).2.2.1⟩
    have eB : Bb U.clusters X univ = (bottoms U.clusters E).card := by
      unfold Bb
      rw [filter_true_of_mem (fun c hc => hnu c (bottoms_sub hc))]
    have eRC : RCb G U.clusters X univ = (ercE G U.clusters X).card := by
      unfold RCb
      rw [filter_true_of_mem (fun c hc => hnu c (ercE_sub hc))]
    have ehc : hcL U.clusters X univ = hcount U.clusters X := by unfold hcL; rw [hfilt]
    have eex : extra X univ = 1 := by unfold extra; rw [ite_eq_left hmU, ite_eq_left rfl]
    have hagg := (aggregate (G := G) hH hw X (F := E) pathE_sub
      (fun hu => (hnu _ hu).2 subset_rfl)
      (fun c hc e he hsub => (mem_filter.1 hc).2.2.2.2 ((mixed_of_pathE he).mono hsub))).2
    have hB := (bL.1 hmU).1
    rw [eB, ehc] at hB
    have hRC : (ercE G U.clusters X).card ≤ recordBound k r (2 * h) :=
      hagg.trans (recordBound_mono hr (by omega))
    unfold bnd blockBound
    rw [eRC, eB, ehc, eex]
    have h1 : (4 * k + 3) * ((ercE G U.clusters X).card + 3 * (bottoms U.clusters E).card) ≤
        (4 * k + 3) * (recordBound k r (2 * h) + 3 * (2 * h)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : recordBound k r (2 * h) + 3 * (2 * h) = (k + 3) * (2 * h) + 2 * (k + 1) * r := by
      unfold recordBound; ring
    rw [h2] at h1
    omega

end CwApprox
