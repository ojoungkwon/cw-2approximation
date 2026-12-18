import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Strict prefix and suffix minima

Facts about the strict running minima of a function `f : ℕ → ℕ` on `{0, …, n}`, used in the proof
of Claim 5.2 (the reordering of one interval of blocks).
-/

open Finset

namespace CwApprox.Minima

/-- Strict prefix minima on `[1, n]`: times `t` with `f t < f u` for all `u < t`. -/
def spm (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun t => ∀ u < t, f t < f u

/-- Strict suffix minima on `[0, n)`: times `t` with `f t < f u` for all `t < u ≤ n`. -/
def ssm (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter fun t => ∀ u ∈ Ioc t n, f t < f u

variable {f : ℕ → ℕ} {n : ℕ}

lemma mem_spm {t : ℕ} : t ∈ spm f n ↔ 1 ≤ t ∧ t ≤ n ∧ ∀ u < t, f t < f u := by
  simp [spm, and_assoc]

lemma mem_ssm {t : ℕ} : t ∈ ssm f n ↔ t < n ∧ ∀ u, t < u → u ≤ n → f t < f u := by
  simp only [ssm, mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu hun => h2 u ⟨hu, hun⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu => h2 u hu.1 hu.2⟩

lemma card_spm_le : (spm f n).card ≤ f 0 := by
  have hlt : ∀ t ∈ spm f n, f t < f 0 := fun t ht =>
    (mem_spm.1 ht).2.2 0 (by have := (mem_spm.1 ht).1; omega)
  have hinj : Set.InjOn f (spm f n) := by
    intro t ht t' ht' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (mem_spm.1 ht').2.2 t h; omega
    · have := (mem_spm.1 ht).2.2 t' h; omega
  calc (spm f n).card = ((spm f n).image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (f 0)).card := card_le_card fun y hy => by
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (hlt t ht)
    _ = f 0 := card_range _

lemma card_ssm_le : (ssm f n).card ≤ f n := by
  have hlt : ∀ t ∈ ssm f n, f t < f n := fun t ht =>
    (mem_ssm.1 ht).2 n (mem_ssm.1 ht).1 le_rfl
  have hinj : Set.InjOn f (ssm f n) := by
    intro t ht t' ht' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (mem_ssm.1 ht).2 t' h (mem_ssm.1 ht').1.le; omega
    · have := (mem_ssm.1 ht').2 t h (mem_ssm.1 ht).1.le; omega
  calc (ssm f n).card = ((ssm f n).image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (f n)).card := card_le_card fun y hy => by
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (hlt t ht)
    _ = f n := card_range _

/-- The last strict prefix minimum up to time `t` (or `0`). -/
def lastSpm (f : ℕ → ℕ) (n t : ℕ) : ℕ := ((spm f n).filter (· ≤ t)).sup id

lemma lastSpm_le (t : ℕ) : lastSpm f n t ≤ t :=
  Finset.sup_le fun _u hu => (mem_filter.1 hu).2

lemma lastSpm_mem_or_zero (t : ℕ) : lastSpm f n t ∈ spm f n ∨ lastSpm f n t = 0 := by
  unfold lastSpm
  by_cases h : ((spm f n).filter (· ≤ t)).Nonempty
  · obtain ⟨u, hu, hmax⟩ := exists_max_image _ id h
    have : ((spm f n).filter (· ≤ t)).sup id = u :=
      le_antisymm (Finset.sup_le fun v hv => hmax v hv) (le_sup (f := id) hu)
    rw [this]
    exact Or.inl (mem_filter.1 hu).1
  · rw [not_nonempty_iff_eq_empty.1 h, sup_empty]
    exact Or.inr rfl

lemma le_lastSpm {t u : ℕ} (hu : u ∈ spm f n) (hut : u ≤ t) : u ≤ lastSpm f n t :=
  le_sup (f := id) (mem_filter.2 ⟨hu, hut⟩)

/-- The value at the last strict prefix minimum up to `t` is the running minimum. -/
lemma lastSpm_min : ∀ t ≤ n, ∀ u ≤ t, f (lastSpm f n t) ≤ f u := by
  intro t
  induction t with
  | zero =>
    intro _ u hu
    have : lastSpm f n 0 = 0 := Nat.le_zero.1 (lastSpm_le 0)
    rw [this, Nat.le_zero.1 hu]
  | succ t ih =>
    intro ht u hu
    by_cases hs : t + 1 ∈ spm f n
    · have he : lastSpm f n (t + 1) = t + 1 :=
        le_antisymm (lastSpm_le _) (le_lastSpm hs le_rfl)
      rw [he]
      rcases Nat.lt_or_ge u (t + 1) with h | h
      · exact ((mem_spm.1 hs).2.2 u h).le
      · rw [Nat.le_antisymm hu h]
    · have he : lastSpm f n (t + 1) = lastSpm f n t := by
        unfold lastSpm
        congr 1
        ext v
        simp only [mem_filter]
        constructor
        · rintro ⟨hv, hvt⟩
          refine ⟨hv, ?_⟩
          rcases Nat.lt_or_ge v (t + 1) with h | h
          · omega
          · exact absurd (Nat.le_antisymm hvt h ▸ hv) hs
        · rintro ⟨hv, hvt⟩; exact ⟨hv, by omega⟩
      rw [he]
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge u (t + 1) with h | h
      · exact ih' u (by omega)
      · have hu' : u = t + 1 := by omega
        subst hu'
        -- `t + 1` is not a strict prefix minimum: some earlier value is at most `f (t + 1)`
        have : ¬ ∀ v < t + 1, f (t + 1) < f v := fun hall =>
          hs (mem_spm.2 ⟨by omega, ht, hall⟩)
        push Not at this
        obtain ⟨v, hv, hfv⟩ := this
        exact (ih' v (by omega)).trans hfv

lemma lastSpm_mono {t t' : ℕ} (h : t ≤ t') : lastSpm f n t ≤ lastSpm f n t' :=
  Finset.sup_mono fun _u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2.trans h⟩

/-- The first global minimizer. -/
def gmin (f : ℕ → ℕ) (n : ℕ) : ℕ := lastSpm f n n

lemma gmin_min : ∀ u ≤ n, f (gmin f n) ≤ f u := lastSpm_min n le_rfl

lemma le_gmin {t : ℕ} (ht : t ∈ spm f n) : t ≤ gmin f n := le_lastSpm ht (mem_spm.1 ht).2.1

lemma gmin_le : gmin f n ≤ n := lastSpm_le n

/-- The first strict suffix minimum at or after `t` (or `n`). -/
def firstSsm (f : ℕ → ℕ) (n t : ℕ) : ℕ :=
  (insert n ((ssm f n).filter (t ≤ ·))).min' (insert_nonempty _ _)

lemma firstSsm_le (t : ℕ) : firstSsm f n t ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

lemma le_firstSsm {t : ℕ} (ht : t ≤ n) : t ≤ firstSsm f n t := by
  apply le_min'
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · exact ht
  · exact (mem_filter.1 hy).2

lemma firstSsm_le_of_mem {t u : ℕ} (hu : u ∈ ssm f n) (htu : t ≤ u) : firstSsm f n t ≤ u :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.2 ⟨hu, htu⟩))

lemma firstSsm_mem_or_n (t : ℕ) : firstSsm f n t ∈ ssm f n ∨ firstSsm f n t = n := by
  have := min'_mem (insert n ((ssm f n).filter (t ≤ ·))) (insert_nonempty _ _)
  rcases mem_insert.1 this with h | h
  · exact Or.inr h
  · exact Or.inl (mem_filter.1 h).1

lemma firstSsm_mono {t t' : ℕ} (h : t ≤ t') : firstSsm f n t ≤ firstSsm f n t' := by
  apply le_min'
  intro y hy
  apply min'_le
  rcases mem_insert.1 hy with rfl | hy
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_filter.1 hy).1, h.trans (mem_filter.1 hy).2⟩)

/-- The value at the first strict suffix minimum after `t` is the suffix minimum. -/
lemma firstSsm_min : ∀ d t, t + d = n → ∀ u, t ≤ u → u ≤ n → f (firstSsm f n t) ≤ f u := by
  intro d
  induction d with
  | zero =>
    intro t ht u hu hun
    have htn : t = n := by omega
    have : firstSsm f n t = n := le_antisymm (firstSsm_le t) (htn ▸ le_firstSsm (by omega))
    rw [this, show u = n by omega]
  | succ d ih =>
    intro t ht u hu hun
    have ih' := ih (t + 1) (by omega)
    by_cases hs : t ∈ ssm f n
    · have he : firstSsm f n t = t :=
        le_antisymm (firstSsm_le_of_mem hs le_rfl) (le_firstSsm (by omega))
      rw [he]
      rcases Nat.lt_or_ge t u with h | h
      · exact ((mem_ssm.1 hs).2 u h hun).le
      · rw [Nat.le_antisymm hu h]
    · have he : firstSsm f n t = firstSsm f n (t + 1) := by
        unfold firstSsm
        congr 1
        ext v
        simp only [mem_insert, mem_filter]
        constructor
        · rintro (h | ⟨hv, htv⟩)
          · exact Or.inl h
          · refine Or.inr ⟨hv, ?_⟩
            rcases Nat.lt_or_ge t v with h | h
            · omega
            · exact absurd (Nat.le_antisymm h htv ▸ hv) hs
        · rintro (h | ⟨hv, htv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hv, by omega⟩
      rw [he]
      rcases Nat.lt_or_ge t u with h | h
      · exact ih' u h hun
      · have hu' : u = t := by omega
        subst hu'
        have : ¬ ∀ v, u < v → v ≤ n → f u < f v := fun hall =>
          hs (mem_ssm.2 ⟨by omega, hall⟩)
        push Not at this
        obtain ⟨v, hv, hvn, hfv⟩ := this
        exact (ih' v hv hvn).trans hfv

lemma firstSsm_min' {t : ℕ} (ht : t ≤ n) {u : ℕ} (hu : t ≤ u) (hun : u ≤ n) :
    f (firstSsm f n t) ≤ f u :=
  firstSsm_min (n - t) t (by omega) u hu hun

/-- The last global minimizer. -/
def lmin (f : ℕ → ℕ) (n : ℕ) : ℕ := firstSsm f n 0

lemma lmin_min {u : ℕ} (hu : u ≤ n) : f (lmin f n) ≤ f u :=
  firstSsm_min' (Nat.zero_le n) (Nat.zero_le u) hu

lemma lmin_le_of_mem {t : ℕ} (ht : t ∈ ssm f n) : lmin f n ≤ t :=
  firstSsm_le_of_mem ht (Nat.zero_le t)

lemma lmin_le : lmin f n ≤ n := firstSsm_le 0

/-- The first minimizer comes before the last one. -/
lemma gmin_le_lmin : gmin f n ≤ lmin f n := by
  by_contra h
  push Not at h
  rcases lastSpm_mem_or_zero (f := f) (n := n) n with hm | hm
  · have := (mem_spm.1 hm).2.2 (lmin f n) h
    have := lmin_min (f := f) (u := gmin f n) gmin_le
    unfold gmin at *
    omega
  · unfold gmin at h; omega

end CwApprox.Minima
