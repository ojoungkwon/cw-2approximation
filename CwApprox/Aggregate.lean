import CwApprox.Hier
import CwApprox.Records

/-!
# Lemma 3.3: counting record changes along paths

We represent an edge of a layout by its lower endpoint (a non-root cluster `c`; the upper endpoint
is `par H c`).  A set `F` of edges satisfying the hypothesis of Lemma 3.3 (no edge of `F` lies
below the sibling of an edge of `F`) is a disjoint union of upward paths.  The quantity `t` (the
number of paths) of the paper enters only through the number of *bottom* edges of `F` (edges of
`F` with no child edge in `F`); each path has at most one bottom edge, so
`(bottoms H F).card ≤ t`.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges of `F` with no child edge in `F`. -/
def bottoms (H F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter fun c => ∀ e ∈ F, IsHier.par H e ≠ c

/-- One step of Lemma 3.1: if `S ⊆ T` and `f(S) = f(T)` then `d(S) ≤ d(T)`. -/
theorem recD_mono_of_recF_eq (A : Finset V) {S T : Finset V} (hST : S ⊆ T)
    (hf : recF G A S = recF G A T) : recD G A S ≤ recD G A T := by
  set As : ℕ → Finset V := fun i => if i = 0 then S ∩ A else T ∩ A with hAs
  set Bs : ℕ → Finset V := fun j => if j = 0 then S ∩ Aᶜ else T ∩ Aᶜ with hBs
  have e00 : As 0 ∪ Bs 0 = S := by
    simp only [hAs, hBs, ite_true]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have e11 : As 1 ∪ Bs 1 = T := by
    simp only [hAs, hBs, one_ne_zero, ite_false]
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have R : Rect G A As Bs 1 1 := {
    subA := fun i => by simp only [hAs]; split_ifs <;> exact inter_subset_right
    subB := fun j => by simp only [hBs]; split_ifs <;> exact inter_subset_right
    monoA := fun i i' hii' hi' => by
      simp only [hAs]
      split_ifs <;> first
        | exact subset_rfl
        | exact inter_subset_inter_right hST
        | omega
    monoB := fun j j' hjj' hj' => by
      simp only [hBs]
      split_ifs <;> first
        | exact subset_rfl
        | exact inter_subset_inter_right hST
        | omega
    hf := by rw [e00, e11]; exact hf }
  have := (R.d_mono_i (Nat.zero_le 1) le_rfl (Nat.zero_le 1)).trans (R.d_mono_j le_rfl
    (Nat.zero_le 1) le_rfl)
  rwa [e00, e11] at this

variable {S : Finset V} {H : Finset (Finset V)}

/-- The sum of the increments of `f` over the edges of `F` inside the subtree at `L` is at most
`f(L)`. -/
theorem sum_increments_le (h : IsHier S H) (A : Finset V) {F : Finset (Finset V)} (hFH : F ⊆ H)
    (hsib : ∀ c ∈ F, ∀ e ∈ F, ¬ e ⊆ IsHier.par H c \ c) :
    ∀ L ∈ H, ∑ c ∈ F.filter (· ⊂ L), (recF G A (IsHier.par H c) - recF G A c) ≤ recF G A L := by
  refine h.induction_on ?_ ?_
  · intro v _
    rw [show F.filter (· ⊂ {v}) = ∅ by
      ext c
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hc hcv
      have hne := h.nonempty c (hFH hc)
      rw [Finset.ssubset_singleton_iff] at hcv
      exact absurd hcv hne.ne_empty]
    simp
  · intro L hL L₁ hL₁ L₂ hL₂ hd hu ih₁ ih₂
    have hp₁ : IsHier.par H L₁ = L := h.par_child hL hL₁ hL₂ hd hu
    have hp₂ : IsHier.par H L₂ = L := h.par_child_right hL hL₁ hL₂ hd hu
    rw [h.sum_ssubset_split hFH _ hL₁ hL₂ hd hu, hp₁, hp₂]
    have hm₁ : recF G A L₁ ≤ recF G A L := recF_mono A (hu ▸ subset_union_left)
    have hm₂ : recF G A L₂ ≤ recF G A L := recF_mono A (hu ▸ subset_union_right)
    have hsup := recF_superadd (G := G) A hd
    rw [hu] at hsup
    by_cases h1 : L₁ ∈ F
    · -- nothing of `F` lies inside `L₂`
      have hsib₁ := hsib L₁ h1
      rw [hp₁, ← hu, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint.2 hd.symm] at hsib₁
      have h2 : L₂ ∉ F := fun h2 => hsib₁ L₂ h2 subset_rfl
      have hempty : F.filter (· ⊂ L₂) = ∅ := by
        ext c
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hc hcL
        exact hsib₁ c hc hcL.1
      rw [hempty, sum_empty, ite_eq_left h1, ite_eq_right h2]
      omega
    · by_cases h2 : L₂ ∈ F
      · have hsib₂ := hsib L₂ h2
        rw [hp₂, ← hu, union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint.2 hd] at hsib₂
        have hempty : F.filter (· ⊂ L₁) = ∅ := by
          ext c
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hc hcL
          exact hsib₂ c hc hcL.1
        rw [hempty, sum_empty, ite_eq_right h1, ite_eq_left h2]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2]
        omega

lemma par_le (_h : IsHier S H) {e M : Finset V} (hM : M ∈ H) (heM : e ⊂ M) :
    IsHier.par H e ⊆ M :=
  inf_le (f := id) (mem_filter.2 ⟨hM, heM⟩)

/-- A non-top cluster whose parent is `L = L₁ ⊔ L₂` is one of `L₁, L₂`. -/
lemma eq_child_of_par (h : IsHier S H) {e L L₁ L₂ : Finset V} (he : e ∈ H) (heS : e ≠ S)
    (hpe : IsHier.par H e = L) (hL₁ : L₁ ∈ H) (hL₂ : L₂ ∈ H) (hd : Disjoint L₁ L₂)
    (hu : L₁ ∪ L₂ = L) : e = L₁ ∨ e = L₂ := by
  have hlt : e ⊂ L := hpe ▸ h.ssubset_par he heS
  rcases h.subset_child hL₁ hL₂ hu he hlt with h1 | h1
  · left
    by_contra hne
    have := par_le h hL₁ (Finset.ssubset_iff_subset_ne.2 ⟨h1, hne⟩)
    rw [hpe] at this
    exact (hu ▸ h.ssubset_of_child_left hL₂ hd).2 this
  · right
    by_contra hne
    have := par_le h hL₂ (Finset.ssubset_iff_subset_ne.2 ⟨h1, hne⟩)
    rw [hpe] at this
    exact (hu ▸ h.ssubset_of_child_right hL₁ hd).2 this

omit [Fintype V] in
lemma filter_ssubset_singleton (h : IsHier S H) {E : Finset (Finset V)} (hEH : E ⊆ H) (v : V) :
    E.filter (· ⊂ {v}) = ∅ := by
  ext c
  simp only [mem_filter, notMem_empty, iff_false, not_and]
  intro hc hcv
  rw [Finset.ssubset_singleton_iff] at hcv
  exact (h.nonempty c (hEH hc)).ne_empty hcv

/-- Potential argument for `d`: along the edges of `E` on which `g` does not decrease, the number
of strict increases inside the subtree at `L` is bounded in terms of the bottom edges. -/
theorem increases_le (h : IsHier S H) {E : Finset (Finset V)} (hEH : E ⊆ H) (hSE : S ∉ E)
    (hsib : ∀ c ∈ E, ∀ e ∈ E, ¬ e ⊆ IsHier.par H c \ c) (g : Finset V → ℕ) (k : ℕ)
    (hgk : ∀ L ∈ H, g L ≤ k) (hmono : ∀ c ∈ E, g c ≤ g (IsHier.par H c)) :
    ∀ L ∈ H, (∑ c ∈ E.filter (· ⊂ L), if g c < g (IsHier.par H c) then 1 else 0) +
        (if L ∈ E then k - g L else 0) ≤
      ∑ c ∈ E.filter (· ⊂ L), (if c ∈ bottoms H E then k - g c else 0) +
        (if L ∈ E then (if L ∈ bottoms H E then k - g L else 0) else 0) := by
  refine h.induction_on ?_ ?_
  · intro v hv
    rw [filter_ssubset_singleton h hEH v]
    simp only [sum_empty, zero_add]
    by_cases h1 : ({v} : Finset V) ∈ E
    · have hb : ({v} : Finset V) ∈ bottoms H E := by
        refine mem_filter.2 ⟨h1, fun e he hpe => ?_⟩
        have hlt := h.ssubset_par (hEH he) (fun heS => hSE (heS ▸ he))
        rw [hpe, Finset.ssubset_singleton_iff] at hlt
        exact (h.nonempty e (hEH he)).ne_empty hlt
      simp only [h1, hb, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte, le_refl]
  · intro L hL L₁ hL₁ L₂ hL₂ hd hu ih₁ ih₂
    have hp₁ : IsHier.par H L₁ = L := h.par_child hL hL₁ hL₂ hd hu
    have hp₂ : IsHier.par H L₂ = L := h.par_child_right hL hL₁ hL₂ hd hu
    rw [h.sum_ssubset_split hEH _ hL₁ hL₂ hd hu, h.sum_ssubset_split hEH _ hL₁ hL₂ hd hu, hp₁, hp₂]
    have hgL := hgk L hL
    by_cases h1 : L₁ ∈ E
    · have hsib₁ := hsib L₁ h1
      rw [hp₁, ← hu, union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint.2 hd.symm] at hsib₁
      have h2 : L₂ ∉ E := fun h2 => hsib₁ L₂ h2 subset_rfl
      have hm₁ : g L₁ ≤ g L := hp₁ ▸ hmono L₁ h1
      have hLb : L ∉ bottoms H E := fun hb => (mem_filter.1 hb).2 L₁ h1 hp₁
      simp only [h1, h2, hLb, ↓reduceIte] at ih₁ ih₂ ⊢
      split_ifs at ih₁ ih₂ ⊢ <;> omega
    · by_cases h2 : L₂ ∈ E
      · have hsib₂ := hsib L₂ h2
        rw [hp₂, ← hu, union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint.2 hd] at hsib₂
        have hm₂ : g L₂ ≤ g L := hp₂ ▸ hmono L₂ h2
        have hLb : L ∉ bottoms H E := fun hb => (mem_filter.1 hb).2 L₂ h2 hp₂
        simp only [h1, h2, hLb, ↓reduceIte] at ih₁ ih₂ ⊢
        split_ifs at ih₁ ih₂ ⊢ <;> omega
      · by_cases hLE : L ∈ E
        · have hLb : L ∈ bottoms H E := by
            refine mem_filter.2 ⟨hLE, fun e he hpe => ?_⟩
            rcases eq_child_of_par h (hEH he) (fun heS => hSE (heS ▸ he)) hpe hL₁ hL₂ hd hu
              with rfl | rfl
            · exact h1 he
            · exact h2 he
          simp only [h1, h2, hLE, hLb, ↓reduceIte] at ih₁ ih₂ ⊢
          omega
        · simp only [h1, h2, hLE, ↓reduceIte] at ih₁ ih₂ ⊢
          omega

/-- **Lemma 3.3.** Let `U` be a layout of width at most `k`, and let `F` be a set of edges (given by
their lower clusters) such that no edge of `F` lies in the subtree of the sibling of an edge of
`F`.  Then at most `2s` edges of `F` increase `f`, and the records at the endpoints differ on at
most `c(k, s, t) = 2s + k(t + 2s)` edges of `F`, where `s` is the cut rank of `A` and `t` is the
number of bottom edges of `F` (at most the number of paths forming `F`). -/
theorem aggregate (h : IsHier univ H) {k : ℕ} (hw : ∀ L ∈ H, outCompl G L ≤ k) (A : Finset V)
    {F : Finset (Finset V)} (hFH : F ⊆ H) (hroot : (univ : Finset V) ∉ F)
    (hsib : ∀ c ∈ F, ∀ e ∈ F, ¬ e ⊆ IsHier.par H c \ c) :
    (F.filter fun c => recF G A c < recF G A (IsHier.par H c)).card ≤ 2 * cutRank G A ∧
    (F.filter fun c => (recF G A c, recD G A c) ≠
        (recF G A (IsHier.par H c), recD G A (IsHier.par H c))).card ≤
      recordBound k (cutRank G A) (bottoms H F).card := by
  classical
  have hFall : F.filter (· ⊂ (univ : Finset V)) = F := by
    ext c
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hc
    exact Finset.ssubset_iff_subset_ne.2 ⟨subset_univ c, fun he => hroot (he ▸ hc)⟩
  have hpar : ∀ c ∈ F, c ⊆ IsHier.par H c := fun c hc =>
    (h.ssubset_par (hFH hc) (fun he => hroot (he ▸ hc))).1
  have fmono : ∀ c ∈ F, recF G A c ≤ recF G A (IsHier.par H c) :=
    fun c hc => recF_mono A (hpar c hc)
  -- part 1: increments of `f`
  have hsum := sum_increments_le (G := G) h A hFH hsib univ h.top_mem
  rw [hFall, recF_univ] at hsum
  set incF := F.filter fun c => recF G A c < recF G A (IsHier.par H c) with hincF
  have h1 : incF.card ≤ 2 * cutRank G A := by
    rw [hincF, card_filter]
    refine le_trans (sum_le_sum fun c hc => ?_) hsum
    split_ifs with hlt
    · omega
    · exact Nat.zero_le _
  refine ⟨h1, ?_⟩
  -- part 2: increments of `d` along `f`-constant edges
  set E := F.filter fun c => recF G A c = recF G A (IsHier.par H c) with hE
  have hEF : E ⊆ F := filter_subset _ _
  have hEH : E ⊆ H := hEF.trans hFH
  have hdk : ∀ L ∈ H, recD G A L ≤ k := fun L hL => (recD_le_outCompl A L).trans (hw L hL)
  have dmono : ∀ c ∈ E, recD G A c ≤ recD G A (IsHier.par H c) := by
    intro c hc
    obtain ⟨hcF, hcf⟩ := mem_filter.1 hc
    exact recD_mono_of_recF_eq A (hpar c hcF) hcf
  have hinc := increases_le h hEH (fun hu => hroot (hEF hu)) (fun c hc e he => hsib c (hEF hc) e
    (hEF he)) (recD G A) k hdk dmono univ h.top_mem
  have hEall : E.filter (· ⊂ (univ : Finset V)) = E := by
    rw [hE, filter_filter]
    ext c
    simp only [mem_filter]
    constructor
    · rintro ⟨hc, h1, -⟩; exact ⟨hc, h1⟩
    · rintro ⟨hc, h1⟩
      exact ⟨hc, h1, Finset.ssubset_iff_subset_ne.2 ⟨subset_univ c, fun he => hroot (he ▸ hc)⟩⟩
  have hUE : (univ : Finset V) ∉ E := fun hu => hroot (hEF hu)
  rw [hEall, ite_eq_right hUE, ite_eq_right hUE, add_zero, add_zero, ← card_filter] at hinc
  -- the right-hand side is at most `k` times the number of bottoms of `E`
  have hB : ∑ c ∈ E, (if c ∈ bottoms H E then k - recD G A c else 0) ≤ k * (bottoms H E).card := by
    rw [← sum_filter]
    calc ∑ c ∈ E.filter (· ∈ bottoms H E), (k - recD G A c)
        ≤ ∑ c ∈ E.filter (· ∈ bottoms H E), k := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = k * (E.filter (· ∈ bottoms H E)).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ k * (bottoms H E).card := by
          apply Nat.mul_le_mul_left
          apply card_le_card
          intro c hc
          exact (mem_filter.1 hc).2
  -- bottoms of `E` are bottoms of `F` or parents of `f`-increasing edges
  have hBE : (bottoms H E).card ≤ (bottoms H F).card + incF.card := by
    have hsd : (bottoms H E \ bottoms H F).card ≤ incF.card := by
      refine card_le_card_of_forall_subsingleton (fun b e => IsHier.par H e = b) ?_ ?_
      · intro b hb
        obtain ⟨hbE, hbF⟩ := mem_sdiff.1 hb
        obtain ⟨hbE', hbEb⟩ := mem_filter.1 hbE
        have hbFF : b ∈ F := hEF hbE'
        have : ¬ ∀ e ∈ F, IsHier.par H e ≠ b := fun hh => hbF (mem_filter.2 ⟨hbFF, hh⟩)
        push Not at this
        obtain ⟨e, he, hpe⟩ := this
        refine ⟨e, mem_filter.2 ⟨he, ?_⟩, hpe⟩
        have heE : e ∉ E := fun heE => hbEb e heE hpe
        have hne : recF G A e ≠ recF G A (IsHier.par H e) := fun heq => heE (mem_filter.2 ⟨he, heq⟩)
        exact lt_of_le_of_ne (fmono e he) hne
      · intro e _ b₁ hb₁ b₂ hb₂
        simp only [Set.mem_ofPred_eq] at hb₁ hb₂
        rw [← hb₁.2, ← hb₂.2]
    have := card_sdiff_add_card_inter (bottoms H E) (bottoms H F)
    have : (bottoms H E ∩ bottoms H F).card ≤ (bottoms H F).card := card_le_card inter_subset_right
    omega
  -- the record changes are `f`-increases or `d`-increases on `E`
  have hsplit : (F.filter fun c => (recF G A c, recD G A c) ≠
      (recF G A (IsHier.par H c), recD G A (IsHier.par H c))) ⊆
      incF ∪ E.filter (fun c => recD G A c < recD G A (IsHier.par H c)) := by
    intro c hc
    obtain ⟨hcF, hne⟩ := mem_filter.1 hc
    rw [mem_union]
    by_cases hf : recF G A c = recF G A (IsHier.par H c)
    · right
      have hcE : c ∈ E := mem_filter.2 ⟨hcF, hf⟩
      refine mem_filter.2 ⟨hcE, lt_of_le_of_ne (dmono c hcE) fun hd => hne ?_⟩
      rw [hf, hd]
    · left
      exact mem_filter.2 ⟨hcF, lt_of_le_of_ne (fmono c hcF) hf⟩
  calc _ ≤ (incF ∪ E.filter (fun c => recD G A c < recD G A (IsHier.par H c))).card :=
        card_le_card hsplit
    _ ≤ incF.card + (E.filter (fun c => recD G A c < recD G A (IsHier.par H c))).card :=
        card_union_le _ _
    _ ≤ 2 * cutRank G A + k * ((bottoms H F).card + 2 * cutRank G A) := by
        have := hinc.trans hB
        have := Nat.mul_le_mul_left k (hBE.trans (Nat.add_le_add_left h1 _))
        omega
    _ = recordBound k (cutRank G A) (bottoms H F).card := by
        unfold recordBound; ring

end CwApprox
