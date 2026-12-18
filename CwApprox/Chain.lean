import CwApprox.Hier

/-!
# Chains of side subtrees

A mixed path of a layout consists of a lower cluster `D` and side subtrees `F₁, …, F_m` attached
one after another; the path clusters are `S_p = D ∪ F₁ ∪ ⋯ ∪ F_p`.  We build the tree obtained by
attaching the side subtrees (in a given order) to a tree on `D`, and record its clusters and its
number of minimal mixed nodes.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The union of a list of sets. -/
def lunion : List (Finset V) → Finset V
  | [] => ∅
  | F :: Fs => F ∪ lunion Fs

omit [Fintype V] in
@[simp] lemma lunion_nil : lunion ([] : List (Finset V)) = ∅ := rfl
omit [Fintype V] in
@[simp] lemma lunion_cons (F : Finset V) (Fs : List (Finset V)) :
    lunion (F :: Fs) = F ∪ lunion Fs := rfl

omit [Fintype V] in
lemma lunion_append (Fs Gs : List (Finset V)) : lunion (Fs ++ Gs) = lunion Fs ∪ lunion Gs := by
  induction Fs with
  | nil => simp
  | cons F Fs ih => simp [ih, union_assoc]

omit [Fintype V] in
lemma mem_lunion {Fs : List (Finset V)} {x : V} : x ∈ lunion Fs ↔ ∃ F ∈ Fs, x ∈ F := by
  induction Fs with
  | nil => simp
  | cons F Fs ih => simp [ih]

omit [Fintype V] in
lemma subset_lunion {Fs : List (Finset V)} {F : Finset V} (h : F ∈ Fs) : F ⊆ lunion Fs :=
  fun _x hx => mem_lunion.2 ⟨F, h, hx⟩

omit [Fintype V] in
lemma lunion_subset {Fs : List (Finset V)} {S : Finset V} (h : ∀ F ∈ Fs, F ⊆ S) :
    lunion Fs ⊆ S := fun x hx => by
  obtain ⟨F, hF, hxF⟩ := mem_lunion.1 hx
  exact h F hF hxF

omit [Fintype V] in
lemma lunion_perm {Fs Gs : List (Finset V)} (h : Fs.Perm Gs) : lunion Fs = lunion Gs := by
  ext x
  simp only [mem_lunion]
  constructor
  · rintro ⟨F, hF, hx⟩; exact ⟨F, h.subset hF, hx⟩
  · rintro ⟨F, hF, hx⟩; exact ⟨F, h.symm.subset hF, hx⟩

omit [Fintype V] in
lemma disjoint_lunion {D : Finset V} {Fs : List (Finset V)} (h : ∀ F ∈ Fs, Disjoint D F) :
    Disjoint D (lunion Fs) := by
  rw [disjoint_left]
  intro x hxD hx
  obtain ⟨F, hF, hxF⟩ := mem_lunion.1 hx
  exact disjoint_left.1 (h F hF) hxD hxF

/-- The sum of the join indicators along a chain. -/
def topSum (C : Finset V) : Finset V → List (Finset V) → ℕ
  | _, [] => 0
  | D, F :: Fs => topInd C D F + topSum C (D ∪ F) Fs

/-- The tree obtained from a tree `HD` on `D` by attaching the subtrees of `H` at `F₁, F₂, …`
one at a time, each under a new root. -/
def chainH (H : Finset (Finset V)) : Finset (Finset V) → Finset V → List (Finset V) →
    Finset (Finset V)
  | HD, _, [] => HD
  | HD, D, F :: Fs => chainH H (IsHier.join HD (H.filter (· ⊆ F)) D F) (D ∪ F) Fs

variable {S : Finset V} {H : Finset (Finset V)}

/-- The hypotheses on a chain. -/
structure ChainOK (H : Finset (Finset V)) (D : Finset V) (Fs : List (Finset V)) : Prop where
  mem : ∀ F ∈ Fs, F ∈ H
  disj : (D :: Fs).Pairwise Disjoint

omit [Fintype V] in
lemma ChainOK.tail {D F : Finset V} {Fs : List (Finset V)} (h : ChainOK H D (F :: Fs)) :
    ChainOK H (D ∪ F) Fs := by
  refine ⟨fun G hG => h.mem G (List.mem_cons_of_mem _ hG), ?_⟩
  have hd := h.disj
  rw [List.pairwise_cons, List.pairwise_cons] at hd
  obtain ⟨hD, hF, hrest⟩ := hd
  rw [List.pairwise_cons]
  exact ⟨fun G hG => disjoint_union_left.2 ⟨hD G (List.mem_cons_of_mem _ hG), hF G hG⟩, hrest⟩

omit [Fintype V] [DecidableEq V] in
lemma ChainOK.disj_head {D F : Finset V} {Fs : List (Finset V)} (h : ChainOK H D (F :: Fs)) :
    Disjoint D F := by
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  exact hd.1 F (List.mem_cons_self)

omit [Fintype V] [DecidableEq V] in
lemma ChainOK.perm {D : Finset V} {Fs Gs : List (Finset V)} (h : ChainOK H D Fs)
    (hp : Fs.Perm Gs) : ChainOK H D Gs :=
  ⟨fun G hG => h.mem G (hp.symm.subset hG),
    ((List.Perm.cons D hp).pairwise_iff (R := Disjoint) fun h => Disjoint.symm h).1 h.disj⟩

omit [Fintype V] in
lemma ChainOK.disjoint_lunion {D : Finset V} {Fs : List (Finset V)} (h : ChainOK H D Fs) :
    Disjoint D (lunion Fs) := by
  apply CwApprox.disjoint_lunion
  have hd := h.disj
  rw [List.pairwise_cons] at hd
  exact hd.1

omit [Fintype V] in
theorem chainH_spec (hH : IsHier S H) {HD : Finset (Finset V)} {D : Finset V}
    {Fs : List (Finset V)} (hD : IsHier D HD) (hc : ChainOK H D Fs) :
    IsHier (D ∪ lunion Fs) (chainH H HD D Fs) := by
  induction Fs generalizing HD D with
  | nil => simpa [chainH] using hD
  | cons F Fs ih =>
    have hF := hc.mem F List.mem_cons_self
    have hJ := IsHier.join_spec hD (hH.sub hF) hc.disj_head
    have := ih hJ hc.tail
    simpa [chainH, union_assoc] using this

omit [Fintype V] in
theorem mem_chainH {HD : Finset (Finset V)} {D M : Finset V} {Fs : List (Finset V)} :
    M ∈ chainH H HD D Fs ↔ M ∈ HD ∨ (∃ F ∈ Fs, M ∈ H ∧ M ⊆ F) ∨
      ∃ p, 1 ≤ p ∧ p ≤ Fs.length ∧ M = D ∪ lunion (Fs.take p) := by
  induction Fs generalizing HD D with
  | nil =>
    simp only [chainH, List.not_mem_nil, false_and, exists_false, List.length_nil, false_or]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨p, hp1, hpl, -⟩)
      · exact h
      · omega
  | cons F Fs ih =>
    rw [chainH, ih, IsHier.mem_join, mem_filter]
    constructor
    · rintro ((h | h | h) | ⟨G, hG, hM⟩ | ⟨p, hp1, hpl, hMp⟩)
      · exact Or.inr (Or.inr ⟨1, le_rfl, by simp, by simp [h]⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨F, List.mem_cons_self, h⟩)
      · exact Or.inr (Or.inl ⟨G, List.mem_cons_of_mem _ hG, hM⟩)
      · refine Or.inr (Or.inr ⟨p + 1, by omega, by simp; omega, ?_⟩)
        rw [hMp]; simp [union_assoc]
    · rintro (h | ⟨G, hG, hM⟩ | ⟨p, hp1, hpl, hMp⟩)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases List.mem_cons.1 hG with rfl | hG
        · exact Or.inl (Or.inr (Or.inr hM))
        · exact Or.inr (Or.inl ⟨G, hG, hM⟩)
      · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rcases Nat.eq_zero_or_pos q with hq | hq
        · subst hq; exact Or.inl (Or.inl (by rw [hMp]; simp))
        · refine Or.inr (Or.inr ⟨q, hq, by simp at hpl; omega, ?_⟩)
          rw [hMp]; simp [union_assoc]

theorem hcount_chainH (hH : IsHier S H) {HD : Finset (Finset V)} {D : Finset V}
    {Fs : List (Finset V)} (hD : IsHier D HD) (hc : ChainOK H D Fs) (C : Finset V) :
    hcount (chainH H HD D Fs) C =
      hcount HD C + (Fs.map fun F => hcount (H.filter (· ⊆ F)) C).sum + topSum C D Fs := by
  induction Fs generalizing HD D with
  | nil => simp [chainH, topSum]
  | cons F Fs ih =>
    have hF := hc.mem F List.mem_cons_self
    have hJ := IsHier.join_spec hD (hH.sub hF) hc.disj_head
    rw [chainH, ih hJ hc.tail, IsHier.hcount_join hD (hH.sub hF) hc.disj_head]
    simp only [List.map_cons, List.sum_cons, topSum]
    ring

omit [Fintype V] in
/-- Every cluster of a chain tree lies in `D ∪ ⋃ Fs`. -/
lemma chainH_width {HD : Finset (Finset V)} {D : Finset V} {Fs : List (Finset V)} {k : ℕ}
    (q : Finset V → ℕ) (hHD : ∀ M ∈ HD, q M ≤ k) (hHF : ∀ F ∈ Fs, ∀ M ∈ H, M ⊆ F → q M ≤ k)
    (hS : ∀ p, 1 ≤ p → p ≤ Fs.length → q (D ∪ lunion (Fs.take p)) ≤ k) :
    ∀ M ∈ chainH H HD D Fs, q M ≤ k := by
  intro M hM
  rcases mem_chainH.1 hM with h | ⟨F, hF, hMH, hMF⟩ | ⟨p, hp1, hpl, rfl⟩
  · exact hHD M h
  · exact hHF F hF M hMH hMF
  · exact hS p hp1 hpl

end CwApprox
