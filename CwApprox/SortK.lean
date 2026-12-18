import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-!
# Stable sorting by a natural number key

`sortK key K L` lists the elements of `L` with key `0`, then those with key `1`, …, up to key `K`,
each group in its original order.  The new order of the side subtrees on a mixed path is obtained
in this way from the move numbers of Claim 5.2.
-/

namespace CwApprox

open List

section SortK

variable {α : Type*} (key : α → ℕ)

/-- Stable sort by a key bounded by `K`. -/
def sortK (K : ℕ) (L : List α) : List α :=
  (range (K + 1)).flatMap fun c => L.filter fun x => key x = c

variable {key}

lemma sortK_zero (L : List α) : sortK key 0 L = L.filter fun x => key x = 0 := by
  simp [sortK]

lemma sortK_succ (K : ℕ) (L : List α) :
    sortK key (K + 1) L = sortK key K L ++ L.filter fun x => key x = K + 1 := by
  unfold sortK
  rw [range_succ, flatMap_append]
  simp

lemma mem_sortK {K : ℕ} {L : List α} {x : α} : x ∈ sortK key K L ↔ x ∈ L ∧ key x ≤ K := by
  simp only [sortK, mem_flatMap, mem_range, mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hx, rfl⟩; exact ⟨hx, by omega⟩
  · rintro ⟨hx, hk⟩; exact ⟨key x, by omega, hx, rfl⟩

lemma sortK_filter {K : ℕ} {L : List α} (p : α → Bool) :
    (sortK key K L).filter p = sortK key K (L.filter p) := by
  simp only [sortK, filter_flatMap, filter_filter]
  congr 1
  funext c
  congr 1
  funext x
  exact Bool.and_comm _ _

lemma sortK_perm_filter (K : ℕ) (L : List α) :
    (sortK key K L).Perm (L.filter fun x => key x ≤ K) := by
  induction K with
  | zero =>
    rw [sortK_zero]
    apply Perm.of_eq
    apply filter_congr
    intro x _
    simp
  | succ K ih =>
    rw [sortK_succ]
    refine (ih.append_right _).trans ?_
    have h := filter_append_perm (fun x => decide (key x ≤ K))
      (L.filter fun x => key x ≤ K + 1)
    rw [filter_filter, filter_filter] at h
    refine Perm.trans ?_ h
    apply Perm.of_eq
    congr 1
    · apply filter_congr
      intro x _
      by_cases h1 : key x ≤ K
      · simp [h1, show key x ≤ K + 1 by omega]
      · simp [h1]
    · apply filter_congr
      intro x _
      by_cases h1 : key x ≤ K
      · simp [h1, show key x ≠ K + 1 by omega]
      · by_cases h2 : key x = K + 1
        · simp [h2]
        · simp [h1, h2, show ¬ key x ≤ K + 1 by omega]

lemma sortK_perm {K : ℕ} {L : List α} (h : ∀ x ∈ L, key x ≤ K) : (sortK key K L).Perm L := by
  refine (sortK_perm_filter K L).trans (Perm.of_eq ?_)
  rw [filter_eq_self]
  intro x hx
  simpa using h x hx

lemma sortK_nil (K : ℕ) : sortK key K ([] : List α) = [] := by
  simp [sortK]

lemma sortK_eq_nil {K : ℕ} {L : List α} (h : ∀ x ∈ L, K < key x) : sortK key K L = [] := by
  rw [eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨hxL, hk⟩ := mem_sortK.1 hx
  have := h x hxL
  omega

/-- Sorting the concatenation of two lists whose keys are strictly separated. -/
lemma sortK_append_of_lt {K : ℕ} {l₁ l₂ : List α} (h : ∀ x ∈ l₁, ∀ y ∈ l₂, key x < key y) :
    sortK key K (l₁ ++ l₂) = sortK key K l₁ ++ sortK key K l₂ := by
  induction K with
  | zero =>
    simp only [sortK_zero, filter_append]
  | succ K ih =>
    simp only [sortK_succ, ih, filter_append, append_assoc]
    congr 1
    by_cases hne : (l₁.filter fun x => key x = K + 1) = []
    · rw [hne]; simp
    · obtain ⟨x, hx⟩ := exists_mem_of_ne_nil _ hne
      have hx0 : key x = K + 1 := by simpa using (mem_filter.1 hx).2
      have hlt : ∀ y ∈ l₂, K + 1 < key y := fun y hy => hx0 ▸ h x (mem_filter.1 hx).1 y hy
      have e1 : (l₂.filter fun y => key y = K + 1) = [] := by
        rw [filter_eq_nil_iff]
        intro y hy
        have := hlt y hy
        simp; omega
      have e2 : sortK key K l₂ = [] := sortK_eq_nil fun y hy => by have := hlt y hy; omega
      rw [e1, e2]; simp

/-- A list whose first element has the least key. -/
lemma sortK_cons_of_le {K : ℕ} {x : α} {L : List α} (hx : key x ≤ K)
    (h : ∀ y ∈ L, key x ≤ key y) : sortK key K (x :: L) = x :: sortK key K L := by
  induction K with
  | zero =>
    have hx0 : key x = 0 := by omega
    simp [sortK_zero, hx0]
  | succ K ih =>
    by_cases hxK : key x ≤ K
    · rw [sortK_succ, ih hxK, sortK_succ, filter_cons]
      have : ¬ key x = K + 1 := by omega
      simp [this]
    · have hxe : key x = K + 1 := by omega
      have e1 : sortK key K (x :: L) = [] := sortK_eq_nil fun y hy => by
        rcases mem_cons.1 hy with rfl | hy
        · omega
        · have := h y hy; omega
      have e2 : sortK key K L = [] := sortK_eq_nil fun y hy => by have := h y hy; omega
      rw [sortK_succ, sortK_succ, e1, e2, filter_cons]
      simp [hxe]

/-- A list already sorted by key is unchanged. -/
lemma sortK_eq_self {K : ℕ} {L : List α} (hs : L.Pairwise fun a b => key a ≤ key b)
    (h : ∀ x ∈ L, key x ≤ K) : sortK key K L = L := by
  induction L with
  | nil => exact sortK_nil K
  | cons x L ih =>
    rw [pairwise_cons] at hs
    rw [sortK_cons_of_le (h x mem_cons_self) hs.1,
      ih hs.2 fun y hy => h y (mem_cons_of_mem _ hy)]

/-- A segment of constant key stays contiguous. -/
lemma sortK_infix {K : ℕ} {l₁ seg l₂ : List α} {c : ℕ} (hc : c ≤ K)
    (hseg : ∀ x ∈ seg, key x = c) : seg <:+: sortK key K (l₁ ++ seg ++ l₂) := by
  have h1 : seg <:+: ((l₁ ++ seg ++ l₂).filter fun x => key x = c) := by
    rw [filter_append, filter_append,
      (filter_eq_self (l := seg)).2 (fun x hx => by simpa using hseg x hx)]
    exact ⟨_, _, rfl⟩
  refine h1.trans ?_
  unfold sortK
  rw [flatMap_def]
  apply infix_of_mem_flatten
  exact mem_map.2 ⟨c, mem_range.2 (by omega), rfl⟩

/-- The sorted list is a concatenation of at most `#keys` groups of constant key. -/
lemma sortK_groups [DecidableEq α] (K : ℕ) (L : List α) :
    ∃ gs : List (List α), sortK key K L = gs.flatten ∧
      gs.length ≤ ((L.map key).toFinset).card ∧
      ∀ g ∈ gs, ∃ c, ∀ x ∈ g, key x = c := by
  set f : ℕ → List α := fun c => L.filter fun x => key x = c with hf
  refine ⟨((range (K + 1)).map f).filter (fun l => l ≠ []), ?_, ?_, ?_⟩
  · rw [flatten_filter_ne_nil, sortK, flatMap_def]
  · rw [filter_map]
    rw [length_map]
    have hnd : ((range (K + 1)).filter ((fun l => decide (l ≠ [])) ∘ f)).Nodup :=
      nodup_range.filter _
    rw [← toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro c hc
    rw [mem_toFinset, mem_filter] at hc
    obtain ⟨-, hne⟩ := hc
    simp only [Function.comp_apply, decide_eq_true_eq] at hne
    obtain ⟨x, hx⟩ := exists_mem_of_ne_nil _ hne
    rw [hf, mem_filter] at hx
    rw [mem_toFinset, mem_map]
    exact ⟨x, hx.1, by simpa using hx.2⟩
  · intro g hg
    obtain ⟨hg', -⟩ := mem_filter.1 hg
    obtain ⟨c, -, rfl⟩ := mem_map.1 hg'
    exact ⟨c, fun x hx => by simpa using (mem_filter.1 hx).2⟩

end SortK

section Lex

variable (key : ℕ → ℕ)

/-- The lexicographic order on `(key x, x)`. -/
def lexR (x y : ℕ) : Prop := key x < key y ∨ (key x = key y ∧ x < y)

instance : DecidableRel (lexR key) := fun x y => by unfold lexR; infer_instance

variable {key}

lemma lexR_asymm {x y : ℕ} (h : lexR key x y) : ¬ lexR key y x := by
  unfold lexR at *; omega

lemma sortK_pairwise_lex {K : ℕ} {L : List ℕ} (hL : L.Pairwise (· < ·)) :
    (sortK key K L).Pairwise (lexR key) := by
  unfold sortK
  rw [pairwise_flatMap]
  constructor
  · intro c _
    refine (hL.sublist filter_sublist).imp_of_mem ?_
    intro a b ha hb hab
    have h1 : key a = c := by simpa using (mem_filter.1 ha).2
    have h2 : key b = c := by simpa using (mem_filter.1 hb).2
    exact Or.inr ⟨h1.trans h2.symm, hab⟩
  · refine pairwise_lt_range.imp ?_
    intro a b hab x hx y hy
    have h1 : key x = a := by simpa using (mem_filter.1 hx).2
    have h2 : key y = b := by simpa using (mem_filter.1 hy).2
    exact Or.inl (by omega)

/-- The first elements of a list sorted by an asymmetric relation. -/
lemma mem_prefix_of_pairwise {β : Type*} {R : β → β → Prop}
    (hasymm : ∀ x y, R x y → ¬ R y x) {a b : List β} {y : β}
    (hl : (a ++ y :: b).Pairwise R) (hnd : (a ++ y :: b).Nodup) {x : β} :
    x ∈ a ++ [y] ↔ x ∈ a ++ y :: b ∧ (x = y ∨ R x y) := by
  rw [pairwise_append] at hl
  obtain ⟨-, hyb, hab⟩ := hl
  rw [pairwise_cons] at hyb
  have hnd' := (nodup_append.1 hnd).2.1
  rw [nodup_cons] at hnd'
  constructor
  · intro hx
    rcases mem_append.1 hx with hx | hx
    · exact ⟨mem_append_left _ hx, Or.inr (hab x hx y mem_cons_self)⟩
    · rw [mem_singleton] at hx
      subst hx
      exact ⟨mem_append_right _ mem_cons_self, Or.inl rfl⟩
  · rintro ⟨hx, hxy⟩
    rcases mem_append.1 hx with hx | hx
    · exact mem_append_left _ hx
    · rcases mem_cons.1 hx with rfl | hxb
      · exact mem_append_right _ (mem_singleton_self _)
      · exfalso
        rcases hxy with rfl | hR
        · exact hnd'.1 hxb
        · exact hasymm _ _ hR (hyb.1 x hxb)

end Lex

end CwApprox
