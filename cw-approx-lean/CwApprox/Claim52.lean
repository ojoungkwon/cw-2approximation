import CwApprox.Minima

/-!
# Claim 5.2: reordering the blocks of one interval

We work with an abstract sequence of blocks `1, …, nb`.  Block `β` lies on side `A` if
`side β = true` and on side `B` otherwise.  `I t` and `J t` are the numbers of side subtrees on
sides `A` and `B` in the first `t` blocks (the *block boundaries* `(i_t, j_t)` of the paper).
The move number `mv β` of a block records in which move of the new sequence the block is
appended; the moves are

* the moves triggered by strict prefix minima of `r_A(i_t)` and `r_B(j_t)` (first phase),
* one `A`-move from the first to the last minimizer of `r_A`, then one `B`-move (connection),
* the moves triggered by strict suffix minima (last phase).

The new sequence appends the blocks by increasing move number (and in their original order
within a move).  We show that every move consists of blocks on one side, that the original order
on each side is preserved, that when a block is appended the coordinate on the other side has a
value of `r` at most the value at which it was originally appended, and that there are at most
`r_A(i₀) + r_B(j₀) + 2 + r_A(i_m) + r_B(j_m) ≤ 4k + 2` moves.
-/

open Finset

namespace CwApprox.Claim52

open Minima

variable (nb : ℕ) (side : ℕ → Bool) (I J : ℕ → ℕ) (rA rB : ℕ → ℕ)

/-- The first element of `S` at or after `β` (or `0`). -/
def kap (S : Finset ℕ) (β : ℕ) : ℕ :=
  if h : (S.filter (β ≤ ·)).Nonempty then (S.filter (β ≤ ·)).min' h else 0

/-- The last element of `S` strictly before `β` (or `0`). -/
def kap' (S : Finset ℕ) (β : ℕ) : ℕ := (S.filter (· < β)).sup id

/-- `t ↦ r_A(i_t)` -/
def fA (rA I : ℕ → ℕ) : ℕ → ℕ := fun t => rA (I t)

/-- `t ↦ r_B(j_t)` -/
def fB (rB J : ℕ → ℕ) : ℕ → ℕ := fun t => rB (J t)

/-- The move number of block `β`. -/
def mv (β : ℕ) : ℕ :=
  if side β then
    if β ≤ gmin (fA rA I) nb then kap (spm (fA rA I) nb) β
    else if β ≤ lmin (fA rA I) nb then nb + 1
    else nb + 3 + kap' (ssm (fA rA I) nb) β
  else
    if β ≤ gmin (fB rB J) nb then kap (spm (fB rB J) nb) β
    else if β ≤ lmin (fB rB J) nb then nb + 2
    else nb + 3 + kap' (ssm (fB rB J) nb) β

section kapLemmas

lemma kap_spec {S : Finset ℕ} {β t : ℕ} (ht : t ∈ S) (hβt : β ≤ t) :
    kap S β ∈ S ∧ β ≤ kap S β ∧ kap S β ≤ t ∧ ∀ u ∈ S, β ≤ u → kap S β ≤ u := by
  have hne : (S.filter (β ≤ ·)).Nonempty := ⟨t, mem_filter.2 ⟨ht, hβt⟩⟩
  unfold kap
  rw [dite_eq_left hne]
  have hm := min'_mem _ hne
  refine ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2, min'_le _ _ (mem_filter.2 ⟨ht, hβt⟩),
    fun u hu hβu => min'_le _ _ (mem_filter.2 ⟨hu, hβu⟩)⟩

lemma kap_mono {S : Finset ℕ} {β β' t : ℕ} (ht : t ∈ S) (hβt : β' ≤ t) (hββ' : β ≤ β') :
    kap S β ≤ kap S β' := by
  obtain ⟨h1, h2, -, -⟩ := kap_spec ht hβt
  exact (kap_spec ht (hββ'.trans hβt)).2.2.2 _ h1 (hββ'.trans h2)

lemma kap'_spec {S : Finset ℕ} {β t : ℕ} (ht : t ∈ S) (htβ : t < β) :
    kap' S β ∈ S ∧ kap' S β < β ∧ t ≤ kap' S β ∧ ∀ u ∈ S, u < β → u ≤ kap' S β := by
  have hne : (S.filter (· < β)).Nonempty := ⟨t, mem_filter.2 ⟨ht, htβ⟩⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image _ id hne
  have he : kap' S β = m :=
    le_antisymm (Finset.sup_le fun v hv => hmax v hv) (le_sup (f := id) hm)
  rw [he]
  exact ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2, hmax t (mem_filter.2 ⟨ht, htβ⟩),
    fun u hu huβ => hmax u (mem_filter.2 ⟨hu, huβ⟩)⟩

lemma kap'_mono {S : Finset ℕ} {β β' : ℕ} (hββ' : β ≤ β') : kap' S β ≤ kap' S β' :=
  Finset.sup_mono fun _u hu =>
    mem_filter.2 ⟨(mem_filter.1 hu).1, lt_of_lt_of_le (mem_filter.1 hu).2 hββ'⟩

end kapLemmas

/-- Hypotheses on the boundaries: an `A`-block increases `I` and keeps `J`, a `B`-block increases
`J` and keeps `I`. -/
structure Bounds : Prop where
  hA : ∀ t, 1 ≤ t → t ≤ nb → side t = true → J t = J (t - 1) ∧ I (t - 1) < I t
  hB : ∀ t, 1 ≤ t → t ≤ nb → side t = false → I t = I (t - 1) ∧ J (t - 1) < J t

variable {nb side I J rA rB}

section Main

variable (hb : Bounds nb side I J)
include hb

lemma side_of_spmA {t : ℕ} (ht : t ∈ spm (fA rA I) nb) : side t = true := by
  obtain ⟨h1, h2, h3⟩ := mem_spm.1 ht
  have := h3 (t - 1) (by omega)
  by_contra hs
  have := (hb.hB t h1 h2 (by simpa using hs)).1
  simp_all [fA]

lemma side_of_spmB {t : ℕ} (ht : t ∈ spm (fB rB J) nb) : side t = false := by
  obtain ⟨h1, h2, h3⟩ := mem_spm.1 ht
  have := h3 (t - 1) (by omega)
  by_contra hs
  have := (hb.hA t h1 h2 (by simpa using hs)).1
  simp_all [fB]

lemma side_of_ssmA {t : ℕ} (ht : t ∈ ssm (fA rA I) nb) : side (t + 1) = true := by
  obtain ⟨h1, h2⟩ := mem_ssm.1 ht
  have := h2 (t + 1) (by omega) (by omega)
  by_contra hs
  have := (hb.hB (t + 1) (by omega) (by omega) (by simpa using hs)).1
  simp_all [fA]

lemma side_of_ssmB {t : ℕ} (ht : t ∈ ssm (fB rB J) nb) : side (t + 1) = false := by
  obtain ⟨h1, h2⟩ := mem_ssm.1 ht
  have := h2 (t + 1) (by omega) (by omega)
  by_contra hs
  have := (hb.hA (t + 1) (by omega) (by omega) (by simpa using hs)).1
  simp_all [fB]

end Main

/-! The values of `mv` in each phase. -/

section Phases


/-- In the first phase, the first minimizer is a strict prefix minimum. -/
lemma gmin_mem_spm {f : ℕ → ℕ} {β : ℕ} (h1 : 1 ≤ β) (hβ : β ≤ gmin f nb) : gmin f nb ∈ spm f nb := by
  rcases lastSpm_mem_or_zero (f := f) (n := nb) nb with h | h
  · exact h
  · unfold gmin at hβ; omega

/-- In the last phase, the last minimizer is a strict suffix minimum. -/
lemma lmin_mem_ssm {f : ℕ → ℕ} {β : ℕ} (hβ : lmin f nb < β) (hβn : β ≤ nb) :
    lmin f nb ∈ ssm f nb := by
  rcases firstSsm_mem_or_n (f := f) (n := nb) 0 with h | h
  · exact h
  · unfold lmin at hβ; omega

end Phases

/-- The value of `mv` for a block on side `A` in the first phase. -/
lemma mv_A1 {β : ℕ} (hs : side β = true) (h : β ≤ gmin (fA rA I) nb) :
    mv nb side I J rA rB β = kap (spm (fA rA I) nb) β := by
  simp [mv, hs, h]

lemma mv_A2 {β : ℕ} (hs : side β = true) (h : ¬ β ≤ gmin (fA rA I) nb)
    (h' : β ≤ lmin (fA rA I) nb) : mv nb side I J rA rB β = nb + 1 := by
  simp [mv, hs, h, h']

lemma mv_A3 {β : ℕ} (hs : side β = true) (h : ¬ β ≤ gmin (fA rA I) nb)
    (h' : ¬ β ≤ lmin (fA rA I) nb) :
    mv nb side I J rA rB β = nb + 3 + kap' (ssm (fA rA I) nb) β := by
  simp [mv, hs, h, h']

lemma mv_B1 {β : ℕ} (hs : side β = false) (h : β ≤ gmin (fB rB J) nb) :
    mv nb side I J rA rB β = kap (spm (fB rB J) nb) β := by
  simp [mv, hs, h]

lemma mv_B2 {β : ℕ} (hs : side β = false) (h : ¬ β ≤ gmin (fB rB J) nb)
    (h' : β ≤ lmin (fB rB J) nb) : mv nb side I J rA rB β = nb + 2 := by
  simp [mv, hs, h, h']

lemma mv_B3 {β : ℕ} (hs : side β = false) (h : ¬ β ≤ gmin (fB rB J) nb)
    (h' : ¬ β ≤ lmin (fB rB J) nb) :
    mv nb side I J rA rB β = nb + 3 + kap' (ssm (fB rB J) nb) β := by
  simp [mv, hs, h, h']

/-- Range facts: first-phase values are at most `nb`. -/
lemma kap_le_nb {f : ℕ → ℕ} {β : ℕ} (h1 : 1 ≤ β) (hβ : β ≤ gmin f nb) :
    kap (spm f nb) β ≤ nb ∧ β ≤ kap (spm f nb) β ∧ kap (spm f nb) β ∈ spm f nb := by
  have hg := gmin_mem_spm h1 hβ
  obtain ⟨hk, hβk, hkg, -⟩ := kap_spec hg hβ
  exact ⟨hkg.trans gmin_le, hβk, hk⟩

section Theorems

variable (hb : Bounds nb side I J)
include hb

/-- Validity for an `A`-block: when it is appended, the `B`-coordinate is `j_x` for some boundary
`x` with `r_B(j_x)` at most the value at the block's original position. -/
theorem valid_A {β : ℕ} (h1 : 1 ≤ β) (hβ : β ≤ nb) (hs : side β = true) :
    ∃ x ≤ nb, (∀ β', 1 ≤ β' → β' ≤ nb → side β' = false →
      (mv nb side I J rA rB β' < mv nb side I J rA rB β ↔ β' ≤ x)) ∧
      rB (J x) ≤ rB (J (β - 1)) := by
  have hgl : gmin (fB rB J) nb ≤ lmin (fB rB J) nb := gmin_le_lmin
  by_cases hp1 : β ≤ gmin (fA rA I) nb
  · obtain ⟨hκn, hβκ, hκ⟩ := kap_le_nb h1 hp1
    have hκ1 : 1 ≤ kap (spm (fA rA I) nb) β := (mem_spm.1 hκ).1
    refine ⟨lastSpm (fB rB J) nb (kap (spm (fA rA I) nb) β - 1),
      (lastSpm_le _).trans (by omega), ?_, ?_⟩
    · intro β' h1' hβ' hs'
      rw [mv_A1 hs hp1]
      by_cases hq1 : β' ≤ gmin (fB rB J) nb
      · rw [mv_B1 hs' hq1]
        obtain ⟨-, hβ'κ', hκ'⟩ := kap_le_nb h1' hq1
        constructor
        · intro hlt
          exact hβ'κ'.trans (le_lastSpm hκ' (by omega))
        · intro hle
          rcases lastSpm_mem_or_zero (f := (fB rB J)) (n := nb) (kap (spm (fA rA I) nb) β - 1) with hm | hm
          · have := (kap_spec hm hle).2.2.1
            have := lastSpm_le (f := (fB rB J)) (n := nb) (kap (spm (fA rA I) nb) β - 1)
            omega
          · omega
      · have hval : nb + 2 ≤ mv nb side I J rA rB β' := by
          by_cases hq2 : β' ≤ lmin (fB rB J) nb
          · rw [mv_B2 hs' hq1 hq2]
          · rw [mv_B3 hs' hq1 hq2]; omega
        have hx : lastSpm (fB rB J) nb (kap (spm (fA rA I) nb) β - 1) ≤ gmin (fB rB J) nb :=
          lastSpm_mono (by omega)
        constructor
        · intro hlt; omega
        · intro hle; omega
    · exact lastSpm_min (f := fB rB J) (n := nb) (kap (spm (fA rA I) nb) β - 1) (by omega)
        (β - 1) (by omega)
  · by_cases hp2 : β ≤ lmin (fA rA I) nb
    · refine ⟨gmin (fB rB J) nb, gmin_le, ?_, gmin_min (f := fB rB J) (n := nb) (β - 1) (by omega)⟩
      intro β' h1' hβ' hs'
      rw [mv_A2 hs hp1 hp2]
      by_cases hq1 : β' ≤ gmin (fB rB J) nb
      · rw [mv_B1 hs' hq1]
        have := (kap_le_nb h1' hq1).1
        constructor <;> intro <;> omega
      · by_cases hq2 : β' ≤ lmin (fB rB J) nb
        · rw [mv_B2 hs' hq1 hq2]; constructor <;> intro <;> omega
        · rw [mv_B3 hs' hq1 hq2]; constructor <;> intro <;> omega
    · have hl := lmin_mem_ssm (by omega : lmin (fA rA I) nb < β) hβ
      obtain ⟨hκ, hκβ, hlκ, -⟩ := kap'_spec hl (by omega : lmin (fA rA I) nb < β)
      refine ⟨firstSsm (fB rB J) nb (kap' (ssm (fA rA I) nb) β), firstSsm_le _, ?_, ?_⟩
      · intro β' h1' hβ' hs'
        rw [mv_A3 hs hp1 hp2]
        have hlx : lmin (fB rB J) nb ≤ firstSsm (fB rB J) nb (kap' (ssm (fA rA I) nb) β) :=
          firstSsm_mono (Nat.zero_le _)
        by_cases hq2 : β' ≤ lmin (fB rB J) nb
        · have hval : mv nb side I J rA rB β' ≤ nb + 2 := by
            by_cases hq1 : β' ≤ gmin (fB rB J) nb
            · rw [mv_B1 hs' hq1]; have := (kap_le_nb h1' hq1).1; omega
            · rw [mv_B2 hs' hq1 hq2]
          constructor
          · intro; omega
          · intro; omega
        · have hq1 : ¬ β' ≤ gmin (fB rB J) nb := by omega
          rw [mv_B3 hs' hq1 hq2]
          have hlB := lmin_mem_ssm (by omega : lmin (fB rB J) nb < β') hβ'
          obtain ⟨hκ', hκ'β', hlκ', hmax'⟩ := kap'_spec hlB (by omega : lmin (fB rB J) nb < β')
          constructor
          · intro hlt
            by_contra hgt
            push Not at hgt
            rcases firstSsm_mem_or_n (f := (fB rB J)) (n := nb) (kap' (ssm (fA rA I) nb) β) with hm | hm
            · have h3 := hmax' _ hm hgt
              have h4 := le_firstSsm (f := (fB rB J)) (n := nb) (t := kap' (ssm (fA rA I) nb) β) (by omega)
              omega
            · omega
          · intro hle
            by_contra hge
            push Not at hge
            have := firstSsm_le_of_mem hκ' (show kap' (ssm (fA rA I) nb) β ≤ kap' (ssm (fB rB J) nb) β' by omega)
            omega
      · exact firstSsm_min' (f := fB rB J) (n := nb) (t := kap' (ssm (fA rA I) nb) β)
          (u := β - 1) (by omega) (by omega) (by omega)

/-- Validity for a `B`-block. -/
theorem valid_B {β : ℕ} (h1 : 1 ≤ β) (hβ : β ≤ nb) (hs : side β = false) :
    ∃ x ≤ nb, (∀ β', 1 ≤ β' → β' ≤ nb → side β' = true →
      (mv nb side I J rA rB β' < mv nb side I J rA rB β ↔ β' ≤ x)) ∧
      rA (I x) ≤ rA (I (β - 1)) := by
  have hgl : gmin (fA rA I) nb ≤ lmin (fA rA I) nb := gmin_le_lmin
  by_cases hp1 : β ≤ gmin (fB rB J) nb
  · obtain ⟨hκn, hβκ, hκ⟩ := kap_le_nb h1 hp1
    have hκ1 : 1 ≤ kap (spm (fB rB J) nb) β := (mem_spm.1 hκ).1
    refine ⟨lastSpm (fA rA I) nb (kap (spm (fB rB J) nb) β - 1),
      (lastSpm_le _).trans (by omega), ?_, ?_⟩
    · intro β' h1' hβ' hs'
      rw [mv_B1 hs hp1]
      by_cases hq1 : β' ≤ gmin (fA rA I) nb
      · rw [mv_A1 hs' hq1]
        obtain ⟨-, hβ'κ', hκ'⟩ := kap_le_nb h1' hq1
        constructor
        · intro hlt
          exact hβ'κ'.trans (le_lastSpm hκ' (by omega))
        · intro hle
          rcases lastSpm_mem_or_zero (f := (fA rA I)) (n := nb) (kap (spm (fB rB J) nb) β - 1) with hm | hm
          · have := (kap_spec hm hle).2.2.1
            have := lastSpm_le (f := (fA rA I)) (n := nb) (kap (spm (fB rB J) nb) β - 1)
            omega
          · omega
      · have hval : nb + 1 ≤ mv nb side I J rA rB β' := by
          by_cases hq2 : β' ≤ lmin (fA rA I) nb
          · rw [mv_A2 hs' hq1 hq2]
          · rw [mv_A3 hs' hq1 hq2]; omega
        have hx : lastSpm (fA rA I) nb (kap (spm (fB rB J) nb) β - 1) ≤ gmin (fA rA I) nb :=
          lastSpm_mono (by omega)
        constructor
        · intro hlt; omega
        · intro hle; omega
    · exact lastSpm_min (f := fA rA I) (n := nb) (kap (spm (fB rB J) nb) β - 1) (by omega)
        (β - 1) (by omega)
  · by_cases hp2 : β ≤ lmin (fB rB J) nb
    · refine ⟨lmin (fA rA I) nb, lmin_le, ?_, lmin_min (f := fA rA I) (n := nb) (u := β - 1)
        (by omega)⟩
      intro β' h1' hβ' hs'
      rw [mv_B2 hs hp1 hp2]
      by_cases hq1 : β' ≤ gmin (fA rA I) nb
      · rw [mv_A1 hs' hq1]
        have := (kap_le_nb h1' hq1).1
        constructor <;> intro <;> omega
      · by_cases hq2 : β' ≤ lmin (fA rA I) nb
        · rw [mv_A2 hs' hq1 hq2]; constructor <;> intro <;> omega
        · rw [mv_A3 hs' hq1 hq2]; constructor <;> intro <;> omega
    · have hl := lmin_mem_ssm (by omega : lmin (fB rB J) nb < β) hβ
      obtain ⟨hκ, hκβ, hlκ, -⟩ := kap'_spec hl (by omega : lmin (fB rB J) nb < β)
      refine ⟨firstSsm (fA rA I) nb (kap' (ssm (fB rB J) nb) β), firstSsm_le _, ?_, ?_⟩
      · intro β' h1' hβ' hs'
        rw [mv_B3 hs hp1 hp2]
        have hlx : lmin (fA rA I) nb ≤ firstSsm (fA rA I) nb (kap' (ssm (fB rB J) nb) β) :=
          firstSsm_mono (Nat.zero_le _)
        by_cases hq2 : β' ≤ lmin (fA rA I) nb
        · have hval : mv nb side I J rA rB β' ≤ nb + 1 := by
            by_cases hq1 : β' ≤ gmin (fA rA I) nb
            · rw [mv_A1 hs' hq1]; have := (kap_le_nb h1' hq1).1; omega
            · rw [mv_A2 hs' hq1 hq2]
          constructor
          · intro; omega
          · intro; omega
        · have hq1 : ¬ β' ≤ gmin (fA rA I) nb := by omega
          rw [mv_A3 hs' hq1 hq2]
          have hlA := lmin_mem_ssm (by omega : lmin (fA rA I) nb < β') hβ'
          obtain ⟨hκ', hκ'β', hlκ', hmax'⟩ := kap'_spec hlA (by omega : lmin (fA rA I) nb < β')
          constructor
          · intro hlt
            by_contra hgt
            push Not at hgt
            rcases firstSsm_mem_or_n (f := (fA rA I)) (n := nb) (kap' (ssm (fB rB J) nb) β) with hm | hm
            · have h3 := hmax' _ hm hgt
              have h4 := le_firstSsm (f := (fA rA I)) (n := nb) (t := kap' (ssm (fB rB J) nb) β) (by omega)
              omega
            · omega
          · intro hle
            by_contra hge
            push Not at hge
            have := firstSsm_le_of_mem hκ' (show kap' (ssm (fB rB J) nb) β ≤ kap' (ssm (fA rA I) nb) β' by omega)
            omega
      · exact firstSsm_min' (f := fA rA I) (n := nb) (t := kap' (ssm (fB rB J) nb) β)
          (u := β - 1) (by omega) (by omega) (by omega)

/-- The original order is preserved on each side. -/
theorem mono {β β' : ℕ} (h1 : 1 ≤ β) (hββ' : β ≤ β') (_hβ' : β' ≤ nb)
    (hs : side β = side β') :
    mv nb side I J rA rB β ≤ mv nb side I J rA rB β' := by
  cases hsβ : side β with
  | true =>
    have hs' : side β' = true := hs ▸ hsβ
    by_cases hq1 : β' ≤ gmin (fA rA I) nb
    · have hp1 : β ≤ gmin (fA rA I) nb := hββ'.trans hq1
      rw [mv_A1 hsβ hp1, mv_A1 hs' hq1]
      exact kap_mono (gmin_mem_spm h1 hp1) hq1 hββ'
    · by_cases hp1 : β ≤ gmin (fA rA I) nb
      · rw [mv_A1 hsβ hp1]
        have := (kap_le_nb h1 hp1).1
        by_cases hq2 : β' ≤ lmin (fA rA I) nb
        · rw [mv_A2 hs' hq1 hq2]; omega
        · rw [mv_A3 hs' hq1 hq2]; omega
      · by_cases hq2 : β' ≤ lmin (fA rA I) nb
        · rw [mv_A2 hsβ hp1 (hββ'.trans hq2), mv_A2 hs' hq1 hq2]
        · by_cases hp2 : β ≤ lmin (fA rA I) nb
          · rw [mv_A2 hsβ hp1 hp2, mv_A3 hs' hq1 hq2]; omega
          · rw [mv_A3 hsβ hp1 hp2, mv_A3 hs' hq1 hq2]
            have := kap'_mono (S := ssm (fA rA I) nb) hββ'
            omega
  | false =>
    have hs' : side β' = false := hs ▸ hsβ
    by_cases hq1 : β' ≤ gmin (fB rB J) nb
    · have hp1 : β ≤ gmin (fB rB J) nb := hββ'.trans hq1
      rw [mv_B1 hsβ hp1, mv_B1 hs' hq1]
      exact kap_mono (gmin_mem_spm h1 hp1) hq1 hββ'
    · by_cases hp1 : β ≤ gmin (fB rB J) nb
      · rw [mv_B1 hsβ hp1]
        have := (kap_le_nb h1 hp1).1
        by_cases hq2 : β' ≤ lmin (fB rB J) nb
        · rw [mv_B2 hs' hq1 hq2]; omega
        · rw [mv_B3 hs' hq1 hq2]; omega
      · by_cases hq2 : β' ≤ lmin (fB rB J) nb
        · rw [mv_B2 hsβ hp1 (hββ'.trans hq2), mv_B2 hs' hq1 hq2]
        · by_cases hp2 : β ≤ lmin (fB rB J) nb
          · rw [mv_B2 hsβ hp1 hp2, mv_B3 hs' hq1 hq2]; omega
          · rw [mv_B3 hsβ hp1 hp2, mv_B3 hs' hq1 hq2]
            have := kap'_mono (S := ssm (fB rB J) nb) hββ'
            omega

/-- Every move consists of blocks on one side. -/
theorem single_side {β β' : ℕ} (h1 : 1 ≤ β) (hβ : β ≤ nb) (h1' : 1 ≤ β') (hβ' : β' ≤ nb)
    (he : mv nb side I J rA rB β = mv nb side I J rA rB β') : side β = side β' := by
  -- the case of different sides is impossible
  have key : ∀ β β', 1 ≤ β → β ≤ nb → 1 ≤ β' → β' ≤ nb → side β = true → side β' = false →
      mv nb side I J rA rB β ≠ mv nb side I J rA rB β' := by
    intro β β' h1 hβ h1' hβ' hs hs' he
    by_cases hp1 : β ≤ gmin (fA rA I) nb
    · obtain ⟨hκn, -, hκ⟩ := kap_le_nb h1 hp1
      rw [mv_A1 hs hp1] at he
      by_cases hq1 : β' ≤ gmin (fB rB J) nb
      · obtain ⟨-, -, hκ'⟩ := kap_le_nb h1' hq1
        rw [mv_B1 hs' hq1] at he
        have := side_of_spmA hb hκ
        rw [he] at this
        have := side_of_spmB hb hκ'
        simp_all
      · by_cases hq2 : β' ≤ lmin (fB rB J) nb
        · rw [mv_B2 hs' hq1 hq2] at he; omega
        · rw [mv_B3 hs' hq1 hq2] at he; omega
    · by_cases hp2 : β ≤ lmin (fA rA I) nb
      · rw [mv_A2 hs hp1 hp2] at he
        by_cases hq1 : β' ≤ gmin (fB rB J) nb
        · rw [mv_B1 hs' hq1] at he; have := (kap_le_nb h1' hq1).1; omega
        · by_cases hq2 : β' ≤ lmin (fB rB J) nb
          · rw [mv_B2 hs' hq1 hq2] at he; omega
          · rw [mv_B3 hs' hq1 hq2] at he; omega
      · rw [mv_A3 hs hp1 hp2] at he
        by_cases hq1 : β' ≤ gmin (fB rB J) nb
        · rw [mv_B1 hs' hq1] at he; have := (kap_le_nb h1' hq1).1; omega
        · by_cases hq2 : β' ≤ lmin (fB rB J) nb
          · rw [mv_B2 hs' hq1 hq2] at he; omega
          · rw [mv_B3 hs' hq1 hq2] at he
            have hl := lmin_mem_ssm (by omega : lmin (fA rA I) nb < β) hβ
            have hκ := (kap'_spec hl (by omega : lmin (fA rA I) nb < β)).1
            have hl' := lmin_mem_ssm (by omega : lmin (fB rB J) nb < β') hβ'
            have hκ' := (kap'_spec hl' (by omega : lmin (fB rB J) nb < β')).1
            have e : kap' (ssm (fA rA I) nb) β = kap' (ssm (fB rB J) nb) β' := by omega
            have := side_of_ssmA hb hκ
            rw [e] at this
            have := side_of_ssmB hb hκ'
            simp_all
  cases hsβ : side β <;> cases hsβ' : side β'
  · rfl
  · exact absurd he.symm (key β' β h1' hβ' h1 hβ hsβ' hsβ)
  · exact absurd he (key β β' h1 hβ h1' hβ' hsβ hsβ')
  · rfl

/-- The number of moves. -/
theorem card_moves :
    ((Icc 1 nb).image (mv nb side I J rA rB)).card ≤
      rA (I 0) + rB (J 0) + 2 + rA (I nb) + rB (J nb) := by
  have hsub : (Icc 1 nb).image (mv nb side I J rA rB) ⊆
      ((spm (fA rA I) nb ∪ spm (fB rB J) nb) ∪ {nb + 1, nb + 2}) ∪
        (ssm (fA rA I) nb ∪ ssm (fB rB J) nb).image (nb + 3 + ·) := by
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, hβn⟩ := mem_Icc.1 hβ
    simp only [mem_union, mem_insert, mem_singleton, mem_image]
    cases hs : side β with
    | true =>
      by_cases hp1 : β ≤ gmin (fA rA I) nb
      · rw [mv_A1 hs hp1]; exact Or.inl (Or.inl (Or.inl (kap_le_nb h1 hp1).2.2))
      · by_cases hp2 : β ≤ lmin (fA rA I) nb
        · rw [mv_A2 hs hp1 hp2]; exact Or.inl (Or.inr (Or.inl rfl))
        · rw [mv_A3 hs hp1 hp2]
          have hl := lmin_mem_ssm (by omega : lmin (fA rA I) nb < β) hβn
          exact Or.inr ⟨_, Or.inl (kap'_spec hl (by omega)).1, rfl⟩
    | false =>
      by_cases hp1 : β ≤ gmin (fB rB J) nb
      · rw [mv_B1 hs hp1]; exact Or.inl (Or.inl (Or.inr (kap_le_nb h1 hp1).2.2))
      · by_cases hp2 : β ≤ lmin (fB rB J) nb
        · rw [mv_B2 hs hp1 hp2]; exact Or.inl (Or.inr (Or.inr rfl))
        · rw [mv_B3 hs hp1 hp2]
          have hl := lmin_mem_ssm (by omega : lmin (fB rB J) nb < β) hβn
          exact Or.inr ⟨_, Or.inr (kap'_spec hl (by omega)).1, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (spm (fA rA I) nb ∪ spm (fB rB J) nb ∪ {nb + 1, nb + 2}).card +
          ((ssm (fA rA I) nb ∪ ssm (fB rB J) nb).image (nb + 3 + ·)).card := card_union_le _ _
    _ ≤ (spm (fA rA I) nb).card + (spm (fB rB J) nb).card + 2 + ((ssm (fA rA I) nb).card + (ssm (fB rB J) nb).card) := by
        gcongr
        · calc _ ≤ (spm (fA rA I) nb ∪ spm (fB rB J) nb).card + ({nb + 1, nb + 2} : Finset ℕ).card :=
                card_union_le _ _
            _ ≤ (spm (fA rA I) nb).card + (spm (fB rB J) nb).card + 2 := by
                gcongr
                · exact card_union_le _ _
                · exact card_le_two
        · exact card_image_le.trans (card_union_le _ _)
    _ ≤ rA (I 0) + rB (J 0) + 2 + (rA (I nb) + rB (J nb)) := by
        have h1 : (spm (fA rA I) nb).card ≤ rA (I 0) := card_spm_le
        have h2 : (spm (fB rB J) nb).card ≤ rB (J 0) := card_spm_le
        have h3 : (ssm (fA rA I) nb).card ≤ rA (I nb) := card_ssm_le
        have h4 : (ssm (fB rB J) nb).card ≤ rB (J nb) := card_ssm_le
        omega
    _ = _ := by omega

end Theorems

end CwApprox.Claim52
