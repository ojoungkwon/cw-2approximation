import CwApprox.Records
import CwApprox.Hier

/-!
# Clique-width and Proposition 2.1 (Rao): `mw(G) ≤ cw(G) ≤ 2 mw(G)`

Clique-expressions use natural-number labels.  A `k`-expression is an expression all of whose
labels are below `k` (the labels `0, …, k - 1` play the role of `[k]`).  The four operations are
the creation `i(v)` of a vertex `v` with label `i`, the disjoint union, `η_{i,j}` (all edges
between labels `i ≠ j`) and `ρ_{i → j}`.
-/

open Finset

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Clique-expressions with natural-number labels. -/
inductive CExpr (V : Type*)
  | vert (v : V) (i : ℕ)
  | union (e₁ e₂ : CExpr V)
  | join (i j : ℕ) (e : CExpr V)
  | relabel (i j : ℕ) (e : CExpr V)

namespace CExpr

/-- The vertices created by an expression. -/
def verts : CExpr V → Finset V
  | vert v _ => {v}
  | union e₁ e₂ => e₁.verts ∪ e₂.verts
  | join _ _ e => e.verts
  | relabel _ _ e => e.verts

/-- The final labels. -/
def lab : CExpr V → V → ℕ
  | vert _ i => fun _ => i
  | union e₁ e₂ => fun x => if x ∈ e₁.verts then e₁.lab x else e₂.lab x
  | join _ _ e => e.lab
  | relabel i j e => fun x => if e.lab x = i then j else e.lab x

/-- The adjacency of the defined graph. -/
def adj : CExpr V → V → V → Prop
  | vert _ _ => fun _ _ => False
  | union e₁ e₂ => fun x y => e₁.adj x y ∨ e₂.adj x y
  | join i j e => fun x y => e.adj x y ∨ (x ∈ e.verts ∧ y ∈ e.verts ∧ x ≠ y ∧
      ((e.lab x = i ∧ e.lab y = j) ∨ (e.lab x = j ∧ e.lab y = i)))
  | relabel _ _ e => e.adj

/-- Disjoint unions are disjoint and `η_{i,j}` uses distinct labels. -/
def Valid : CExpr V → Prop
  | vert _ _ => True
  | union e₁ e₂ => e₁.Valid ∧ e₂.Valid ∧ Disjoint e₁.verts e₂.verts
  | join i j e => i ≠ j ∧ e.Valid
  | relabel _ _ e => e.Valid

/-- All labels of the expression are below `k`: a `k`-expression. -/
def Bounded (k : ℕ) : CExpr V → Prop
  | vert _ i => i < k
  | union e₁ e₂ => e₁.Bounded k ∧ e₂.Bounded k
  | join i j e => i < k ∧ j < k ∧ e.Bounded k
  | relabel i j e => i < k ∧ j < k ∧ e.Bounded k

/-- The expression defines the graph `G`. -/
def Defines (e : CExpr V) (G : SimpleGraph V) : Prop :=
  e.Valid ∧ e.verts = univ ∧ ∀ x y, G.Adj x y ↔ e.adj x y

/-- The clusters of the tree of disjoint unions. -/
def clusters : CExpr V → Finset (Finset V)
  | vert v _ => {{v}}
  | union e₁ e₂ => insert (e₁.verts ∪ e₂.verts) (e₁.clusters ∪ e₂.clusters)
  | join _ _ e => e.clusters
  | relabel _ _ e => e.clusters

/-- The number of operations of an expression. -/
def size : CExpr V → ℕ
  | vert _ _ => 1
  | union e₁ e₂ => e₁.size + e₂.size + 1
  | join _ _ e => e.size + 1
  | relabel _ _ e => e.size + 1

omit [Fintype V] in
lemma adj_mem : ∀ (e : CExpr V) {x y : V}, e.adj x y → x ∈ e.verts ∧ y ∈ e.verts
  | vert _ _, _, _, h => h.elim
  | union e₁ e₂, x, y, h => by
    rcases h with h | h
    · have := adj_mem e₁ h
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := adj_mem e₂ h
      exact ⟨mem_union_right _ this.1, mem_union_right _ this.2⟩
  | join _ _ e, x, y, h => by
    rcases h with h | ⟨hx, hy, -⟩
    · exact adj_mem e h
    · exact ⟨hx, hy⟩
  | relabel _ _ e, x, y, h => adj_mem e h

omit [Fintype V] in
lemma lab_lt {k : ℕ} : ∀ (e : CExpr V), e.Bounded k → ∀ x ∈ e.verts, e.lab x < k
  | vert _ _, h, _, _ => h
  | union e₁ e₂, h, x, hx => by
    simp only [lab]
    split_ifs with h1
    · exact lab_lt e₁ h.1 x h1
    · exact lab_lt e₂ h.2 x ((mem_union.1 hx).resolve_left h1)
  | join _ _ e, h, x, hx => lab_lt e h.2.2 x hx
  | relabel _ _ e, h, x, hx => by
    simp only [lab]
    split_ifs
    · exact h.2.1
    · exact lab_lt e h.2.2 x hx

omit [Fintype V] in
lemma isHier : ∀ e : CExpr V, e.Valid → IsHier e.verts e.clusters
  | vert v _, _ => {
      top_mem := mem_singleton_self _
      subset_top := fun L hL => by rw [mem_singleton.1 hL]; exact subset_rfl
      singleton_mem := fun w hw => by rw [verts, mem_singleton] at hw; rw [hw]; exact mem_singleton_self _
      nonempty := fun L hL => by rw [mem_singleton.1 hL]; exact singleton_nonempty _
      laminar := fun L hL M hM => by rw [mem_singleton.1 hL, mem_singleton.1 hM]; exact Or.inl subset_rfl
      binary := fun L hL hc => by rw [mem_singleton.1 hL] at hc; simp at hc }
  | union e₁ e₂, h => IsHier.join_spec (isHier e₁ h.1) (isHier e₂ h.2.1) h.2.2
  | join _ _ e, h => isHier e h.2
  | relabel _ _ e, h => isHier e h

/-- Vertices of a cluster with the same label at the corresponding subexpression keep the same
label and the same neighbours outside the cluster. -/
lemma label_inv {k : ℕ} : ∀ e : CExpr V, e.Valid → e.Bounded k → ∀ S ∈ e.clusters,
    ∃ f : V → ℕ, (∀ x ∈ S, f x < k) ∧ ∀ x ∈ S, ∀ y ∈ S, f x = f y →
      e.lab x = e.lab y ∧ ∀ z ∈ e.verts, z ∉ S → (e.adj x z ↔ e.adj y z)
  | vert v i, _, hb, S, hS => by
    rw [clusters, mem_singleton] at hS
    subst hS
    refine ⟨fun _ => i, fun _ _ => hb, fun x hx y hy _ => ?_⟩
    rw [mem_singleton] at hx hy
    subst hx hy
    exact ⟨rfl, fun _ _ _ => Iff.rfl⟩
  | union e₁ e₂, hv, hb, S, hS => by
    obtain ⟨hv1, hv2, hd⟩ := hv
    rw [clusters, mem_insert, mem_union] at hS
    rcases hS with rfl | hS | hS
    · refine ⟨(union e₁ e₂).lab, fun x hx => lab_lt (union e₁ e₂) hb x hx,
        fun x _ y _ hxy => ⟨hxy, fun z hz hzS => absurd hz hzS⟩⟩
    · obtain ⟨f, hf, hinv⟩ := label_inv e₁ hv1 hb.1 S hS
      have hS1 := (isHier e₁ hv1).subset_top S hS
      refine ⟨f, hf, fun x hx y hy hxy => ?_⟩
      obtain ⟨hl, ha⟩ := hinv x hx y hy hxy
      refine ⟨by simp only [lab]; rw [ite_eq_left (hS1 hx), ite_eq_left (hS1 hy), hl], ?_⟩
      intro z hz hzS
      simp only [adj]
      rcases mem_union.1 hz with hz1 | hz2
      · have e2 : ∀ w ∈ e₁.verts, ¬ e₂.adj w z := fun w hw h2 =>
          disjoint_left.1 hd hw (adj_mem e₂ h2).1
        rw [or_iff_left (e2 x (hS1 hx)), or_iff_left (e2 y (hS1 hy))]
        exact ha z hz1 hzS
      · have e1 : ∀ w, ¬ e₁.adj w z := fun w h1 => disjoint_left.1 hd (adj_mem e₁ h1).2 hz2
        have e2 : ∀ w ∈ e₁.verts, ¬ e₂.adj w z := fun w hw h2 =>
          disjoint_left.1 hd hw (adj_mem e₂ h2).1
        simp only [e1, e2 x (hS1 hx), e2 y (hS1 hy), or_self]
    · obtain ⟨f, hf, hinv⟩ := label_inv e₂ hv2 hb.2 S hS
      have hS2 := (isHier e₂ hv2).subset_top S hS
      refine ⟨f, hf, fun x hx y hy hxy => ?_⟩
      obtain ⟨hl, ha⟩ := hinv x hx y hy hxy
      have hx1 : x ∉ e₁.verts := fun h => disjoint_left.1 hd h (hS2 hx)
      have hy1 : y ∉ e₁.verts := fun h => disjoint_left.1 hd h (hS2 hy)
      refine ⟨by simp only [lab]; rw [ite_eq_right hx1, ite_eq_right hy1, hl], ?_⟩
      intro z hz hzS
      simp only [adj]
      rcases mem_union.1 hz with hz1 | hz2
      · have e1 : ∀ w ∈ e₂.verts, ¬ e₁.adj w z := fun w hw h1 =>
          disjoint_left.1 hd (adj_mem e₁ h1).1 hw
        have e2 : ∀ w, ¬ e₂.adj w z := fun w h2 => disjoint_left.1 hd hz1 (adj_mem e₂ h2).2
        simp only [e1 x (hS2 hx), e1 y (hS2 hy), e2, or_self]
      · have e1 : ∀ w ∈ e₂.verts, ¬ e₁.adj w z := fun w hw h1 =>
          disjoint_left.1 hd (adj_mem e₁ h1).1 hw
        rw [or_iff_right (e1 x (hS2 hx)), or_iff_right (e1 y (hS2 hy))]
        exact ha z hz2 hzS
  | join i j e, hv, hb, S, hS => by
    obtain ⟨f, hf, hinv⟩ := label_inv e hv.2 hb.2.2 S hS
    have hSe := (isHier e hv.2).subset_top S hS
    refine ⟨f, hf, fun x hx y hy hxy => ?_⟩
    obtain ⟨hl, ha⟩ := hinv x hx y hy hxy
    refine ⟨hl, fun z hz hzS => ?_⟩
    have hxz : x ≠ z := fun h => hzS (h ▸ hx)
    have hyz : y ≠ z := fun h => hzS (h ▸ hy)
    simp only [adj, hl, ha z hz hzS, hSe hx, hSe hy, hxz, hyz, true_and, ne_eq,
      not_false_eq_true]
  | relabel i j e, hv, hb, S, hS => by
    obtain ⟨f, hf, hinv⟩ := label_inv e hv hb.2.2 S hS
    refine ⟨f, hf, fun x hx y hy hxy => ?_⟩
    obtain ⟨hl, ha⟩ := hinv x hx y hy hxy
    exact ⟨by simp only [lab]; rw [hl], ha⟩

end CExpr

/-- The clique-width: the least `k` such that some `k`-expression defines `G`. -/
noncomputable def cliqueWidth (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ e : CExpr V, e.Bounded k ∧ e.Defines G}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Proposition 2.1, first inequality.** A `k`-expression defining `G` gives a layout of
width at most `k`. -/
theorem layout_of_expr {k : ℕ} (e : CExpr V) (hb : e.Bounded k) (hd : e.Defines G) :
    ∃ U : Layout V, U.width G ≤ k := by
  obtain ⟨hv, hverts, hadj⟩ := hd
  have hH := e.isHier hv
  rw [hverts] at hH
  refine ⟨⟨e.clusters, hH⟩, Finset.sup_le fun S hS => ?_⟩
  obtain ⟨f, hf, hinv⟩ := e.label_inv hv hb S hS
  unfold outCompl
  calc (S.image (extNbhd G S)).card ≤ (S.image f).card := by
        apply card_image_le_of_factor
        intro x hx y hy hxy
        rw [extNbhd_eq_iff]
        intro z hz
        rw [hadj, hadj]
        exact (hinv x hx y hy hxy).2 z (by rw [hverts]; exact mem_univ z) hz
    _ ≤ (range k).card := by
        apply card_le_card
        intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        exact mem_range.2 (hf x hx)
    _ = k := card_range k

/-! ### From a layout to a `2k`-expression -/

namespace CExpr

/-- `ρ_{i → i + k}` for `i = 0, …, n - 1`. -/
def shiftE (k : ℕ) : ℕ → CExpr V → CExpr V
  | 0, e => e
  | n + 1, e => relabel n (n + k) (shiftE k n e)

omit [Fintype V] in
lemma shiftE_spec {k : ℕ} (e : CExpr V) (hv : e.Valid) (hb : e.Bounded (2 * k))
    (hl : ∀ x ∈ e.verts, e.lab x < k) : ∀ n ≤ k,
    (shiftE k n e).Valid ∧ (shiftE k n e).Bounded (2 * k) ∧ (shiftE k n e).verts = e.verts ∧
      (shiftE k n e).adj = e.adj ∧
      ∀ x ∈ e.verts, (shiftE k n e).lab x = if e.lab x < n then e.lab x + k else e.lab x
  | 0, _ => ⟨hv, hb, rfl, rfl, fun x _ => by simp [shiftE]⟩
  | n + 1, hn => by
    obtain ⟨hv', hb', hve, had, hla⟩ := shiftE_spec e hv hb hl n (by omega)
    refine ⟨hv', ⟨by omega, by omega, hb'⟩, hve, had, fun x hx => ?_⟩
    have hlx := hl x hx
    simp only [shiftE, lab]
    rw [hla x hx]
    by_cases h1 : e.lab x < n
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : e.lab x = n
      · rw [ite_eq_left h2, ite_eq_left (by omega), h2]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

omit [Fintype V] [DecidableEq V] in
lemma shiftE_size (k : ℕ) (e : CExpr V) : ∀ n, (shiftE k n e).size = e.size + n
  | 0 => rfl
  | n + 1 => by simp only [shiftE, size, shiftE_size k e n]; omega

/-- `η_{i, j + k}` for the pairs `(i, j)` of a list. -/
def joinAll (k : ℕ) : List (ℕ × ℕ) → CExpr V → CExpr V
  | [], e => e
  | p :: ps, e => join p.1 (p.2 + k) (joinAll k ps e)

omit [Fintype V] in
lemma joinAll_spec {k : ℕ} (e : CExpr V) (hv : e.Valid) (hb : e.Bounded (2 * k)) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p.1 < k ∧ p.2 < k) →
    (joinAll k ps e).Valid ∧ (joinAll k ps e).Bounded (2 * k) ∧
      (joinAll k ps e).verts = e.verts ∧ (joinAll k ps e).lab = e.lab ∧
      ∀ x y, (joinAll k ps e).adj x y ↔ e.adj x y ∨ (x ∈ e.verts ∧ y ∈ e.verts ∧ x ≠ y ∧
        ∃ p ∈ ps, (e.lab x = p.1 ∧ e.lab y = p.2 + k) ∨ (e.lab x = p.2 + k ∧ e.lab y = p.1))
  | [], _ => ⟨hv, hb, rfl, rfl, fun x y => by simp [joinAll]⟩
  | p :: ps, hps => by
    obtain ⟨hv', hb', hve, hla, had⟩ := joinAll_spec e hv hb ps
      (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hp := hps p List.mem_cons_self
    refine ⟨⟨by omega, hv'⟩, ⟨by omega, by omega, hb'⟩, hve, hla, fun x y => ?_⟩
    simp only [joinAll, adj]
    rw [had, hve, hla]
    constructor
    · rintro ((h | ⟨hx, hy, hxy, q, hq, hq'⟩) | ⟨hx, hy, hxy, hq'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, hy, hxy, q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact Or.inr ⟨hx, hy, hxy, p, List.mem_cons_self, hq'⟩
    · rintro (h | ⟨hx, hy, hxy, q, hq, hq'⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr ⟨hx, hy, hxy, hq'⟩
        · exact Or.inl (Or.inr ⟨hx, hy, hxy, q, hq, hq'⟩)

omit [Fintype V] [DecidableEq V] in
lemma joinAll_size (k : ℕ) (e : CExpr V) : ∀ ps : List (ℕ × ℕ),
    (joinAll k ps e).size = e.size + ps.length
  | [] => rfl
  | _ :: ps => by simp only [joinAll, size, joinAll_size k e ps, List.length_cons]; omega

omit [Fintype V] in
/-- Merging label classes: relabel so that labels are below `k` and mark exactly the classes of
a function `c` coarser than the labels, when `c` takes at most `k` values. -/
lemma merge_exists {β : Type*} [DecidableEq β] {k : ℕ} (c : V → β) :
    ∀ n, ∀ e : CExpr V,
      2 * (e.verts.image e.lab).card + ((e.verts.image e.lab).filter (k ≤ ·)).card = n →
      e.Valid → e.Bounded (2 * k) →
      (∀ x ∈ e.verts, ∀ y ∈ e.verts, e.lab x = e.lab y → c x = c y) →
      (e.verts.image c).card ≤ k →
      ∃ e' : CExpr V, e'.Valid ∧ e'.Bounded (2 * k) ∧ e'.verts = e.verts ∧ e'.adj = e.adj ∧
        (∀ x ∈ e.verts, e'.lab x < k) ∧
        (∀ x ∈ e.verts, ∀ y ∈ e.verts, (e'.lab x = e'.lab y ↔ c x = c y)) ∧
        e'.size ≤ e.size + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn hv hb href hck
  set Lab := e.verts.image e.lab with hLab
  have hlt := lab_lt e hb
  -- the labels after `ρ_{a → b}`
  have himg : ∀ a b, (relabel a b e).verts.image (relabel a b e).lab =
      Lab.image (fun l => if l = a then b else l) := by
    intro a b
    simp only [verts, lab, hLab, image_image]
    rfl
  by_cases h1 : ∃ x ∈ e.verts, ∃ y ∈ e.verts, c x = c y ∧ e.lab x ≠ e.lab y
  · obtain ⟨x, hx, y, hy, hcxy, hne⟩ := h1
    set a := e.lab y
    set b := e.lab x
    have haL : a ∈ Lab := mem_image_of_mem _ hy
    have hsub : (relabel a b e).verts.image (relabel a b e).lab ⊆ Lab.erase a := by
      rw [himg]
      intro l hl
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      split_ifs with h
      · exact mem_erase.2 ⟨hne, mem_image_of_mem _ hx⟩
      · exact mem_erase.2 ⟨h, hl'⟩
    have hc1 := card_le_card hsub
    have hc2 := card_le_card (filter_subset_filter (k ≤ ·) (hsub.trans (erase_subset _ _)))
    rw [card_erase_of_mem haL] at hc1
    have hpos : 0 < Lab.card := card_pos.2 ⟨a, haL⟩
    obtain ⟨e', h1', h2', h3', h4', h5', h6', h7'⟩ := ih _ (by omega) (relabel a b e) rfl hv
      ⟨hlt y hy, hlt x hx, hb⟩ (by
        intro z hz z' hz' hzz'
        simp only [verts, lab] at hz hz' hzz'
        by_cases ha : e.lab z = a <;> by_cases ha' : e.lab z' = a <;>
          simp only [ha, ha', ite_true, ite_false] at hzz'
        · exact (href z hz y hy ha).trans (href y hy z' hz' ha'.symm)
        · exact (href z hz y hy ha).trans (hcxy.symm.trans (href x hx z' hz' hzz'))
        · exact (href z hz x hx hzz').trans (hcxy.trans (href y hy z' hz' ha'.symm))
        · exact href z hz z' hz' hzz') hck
    refine ⟨e', h1', h2', h3', h4', h5', h6', ?_⟩
    simp only [size] at h7'
    omega
  · push Not at h1
    have hiff : ∀ x ∈ e.verts, ∀ y ∈ e.verts, (e.lab x = e.lab y ↔ c x = c y) :=
      fun x hx y hy => ⟨href x hx y hy, fun h => h1 x hx y hy h⟩
    by_cases h2 : ∃ x ∈ e.verts, k ≤ e.lab x
    · obtain ⟨x, hx, hkx⟩ := h2
      set a := e.lab x
      have haL : a ∈ Lab := mem_image_of_mem _ hx
      have hcard : Lab.card ≤ k := by
        rw [hLab, card_image_eq_of_fibres e.verts e.lab c hiff]
        exact hck
      -- a free label below `k`
      obtain ⟨f, hf, hfL⟩ : ∃ f ∈ range k, f ∉ Lab := by
        by_contra hall
        push Not at hall
        have : range k ⊆ Lab.erase a := fun f hf =>
          mem_erase.2 ⟨fun e => by rw [mem_range] at hf; omega, hall f hf⟩
        have := card_le_card this
        rw [card_erase_of_mem haL, card_range] at this
        have hpos : 0 < Lab.card := card_pos.2 ⟨a, haL⟩
        omega
      rw [mem_range] at hf
      have hsub : (relabel a f e).verts.image (relabel a f e).lab ⊆ insert f (Lab.erase a) := by
        rw [himg]
        intro l hl
        obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
        split_ifs with h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.2 ⟨h, hl'⟩)
      have hc1 := card_le_card hsub
      have hc1' := card_insert_le f (Lab.erase a)
      rw [card_erase_of_mem haL] at hc1'
      have hpos : 0 < Lab.card := card_pos.2 ⟨a, haL⟩
      have hsub2 : ((relabel a f e).verts.image (relabel a f e).lab).filter (k ≤ ·) ⊆
          (Lab.filter (k ≤ ·)).erase a := by
        intro l hl
        rw [mem_filter] at hl
        have := hsub hl.1
        rcases mem_insert.1 this with rfl | hl'
        · omega
        · rw [mem_erase] at hl' ⊢
          exact ⟨hl'.1, mem_filter.2 ⟨hl'.2, hl.2⟩⟩
      have hmemF : a ∈ Lab.filter (k ≤ ·) := mem_filter.2 ⟨haL, hkx⟩
      have hc2 := card_le_card hsub2
      rw [card_erase_of_mem hmemF] at hc2
      have hpos2 : 0 < (Lab.filter (k ≤ ·)).card := card_pos.2 ⟨a, hmemF⟩
      have hfree : ∀ z ∈ e.verts, e.lab z ≠ f := fun z hz h => hfL (h ▸ mem_image_of_mem _ hz)
      obtain ⟨e', h1', h2', h3', h4', h5', h6', h7'⟩ := ih _ (by omega) (relabel a f e) rfl hv
        ⟨hlt x hx, by omega, hb⟩ (by
          intro z hz z' hz' hzz'
          simp only [verts, lab] at hz hz' hzz'
          by_cases ha : e.lab z = a <;> by_cases ha' : e.lab z' = a <;>
            simp only [ha, ha', ite_true, ite_false] at hzz'
          · exact (hiff z hz z' hz').1 (ha.trans ha'.symm)
          · exact absurd hzz'.symm (hfree z' hz')
          · exact absurd hzz' (hfree z hz)
          · exact (hiff z hz z' hz').1 hzz') hck
      refine ⟨e', h1', h2', h3', h4', h5', h6', ?_⟩
      simp only [size] at h7'
      omega
    · push Not at h2
      exact ⟨e, hv, hb, rfl, rfl, h2, hiff, Nat.le_add_right _ _⟩

end CExpr

/-- **Proposition 2.1, second inequality, with the size of the expression.**  A layout of width
at most `k ≥ 1` gives a `2k`-expression defining `G` with at most `(2n - 1)(k² + 7k + 1)`
operations: each of the `2n - 1` nodes adds one union, `k` relabelings shifting the labels of
the second child, at most `k²` joins (one per pair of labels to join) and at most `6k`
relabelings merging the classes (`O(k²)` operations per node, as in the paper). -/
theorem expr_of_layout_size {k : ℕ} (hk : 1 ≤ k) (U : Layout V) (hU : U.width G ≤ k) :
    ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G ∧
      e.size ≤ (2 * Fintype.card V - 1) * (k * k + 7 * k + 1) := by
  have hw : ∀ S ∈ U.clusters, outCompl G S ≤ k := fun S hS =>
    (Finset.le_sup (f := outCompl G) hS).trans hU
  have key : ∀ S ∈ U.clusters, ∃ e : CExpr V, e.Valid ∧ e.Bounded (2 * k) ∧ e.verts = S ∧
      (∀ x y, e.adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y) ∧ (∀ x ∈ S, e.lab x < k) ∧
      (∀ x ∈ S, ∀ y ∈ S, (e.lab x = e.lab y ↔ extNbhd G S x = extNbhd G S y)) ∧
      e.size ≤ (2 * S.card - 1) * (k * k + 7 * k + 1) := by
    refine U.isHier.induction_on ?_ ?_
    · intro v _
      refine ⟨CExpr.vert v 0, trivial, by show 0 < 2 * k; omega, rfl, ?_, ?_, ?_, ?_⟩
      · intro x y
        simp only [CExpr.adj, mem_singleton, false_iff, not_and]
        rintro rfl rfl
        exact G.irrefl
      · intro x _; show 0 < k; omega
      · intro x hx y hy
        rw [mem_singleton] at hx hy
        subst hx hy
        simp
      · show 1 ≤ (2 * ({v} : Finset V).card - 1) * (k * k + 7 * k + 1)
        rw [card_singleton]
        omega
    · intro S hS S₁ h1 S₂ h2 hd hu ih1 ih2
      obtain ⟨e₁, hv1, hb1, hve1, had1, hl1, hc1, hs1⟩ := ih1
      obtain ⟨e₂, hv2, hb2, hve2, had2, hl2, hc2, hs2⟩ := ih2
      obtain ⟨hv2', hb2', hve2', had2', hla2'⟩ := CExpr.shiftE_spec e₂ hv2 hb2
        (fun x hx => hl2 x (hve2 ▸ hx)) k le_rfl
      set e₂' := CExpr.shiftE k k e₂ with he₂'
      have hl2' : ∀ x ∈ S₂, e₂'.lab x = e₂.lab x + k := fun x hx => by
        rw [hla2' x (hve2 ▸ hx), ite_eq_left (hl2 x hx)]
      set u := CExpr.union e₁ e₂' with hu'
      have hvu : u.Valid := ⟨hv1, hv2', by rw [hve1, hve2', hve2]; exact hd⟩
      have hbu : u.Bounded (2 * k) := ⟨hb1, hb2'⟩
      have hveu : u.verts = S := by
        show e₁.verts ∪ e₂'.verts = S
        rw [hve1, hve2', hve2, hu]
      have hlu1 : ∀ x ∈ S₁, u.lab x = e₁.lab x := fun x hx => by
        show (if x ∈ e₁.verts then _ else _) = _
        rw [ite_eq_left (hve1 ▸ hx)]
      have hlu2 : ∀ x ∈ S₂, u.lab x = e₂.lab x + k := fun x hx => by
        show (if x ∈ e₁.verts then _ else _) = _
        rw [ite_eq_right (fun h => disjoint_left.1 hd (hve1 ▸ h) hx), hl2' x hx]
      -- the class argument
      have hcls : ∀ x ∈ S₁, ∀ x₀ ∈ S₁, ∀ y ∈ S₂, ∀ y₀ ∈ S₂, e₁.lab x = e₁.lab x₀ →
          e₂.lab y = e₂.lab y₀ → G.Adj x₀ y₀ → G.Adj x y := by
        intro x hx x₀ hx₀ y hy y₀ hy₀ hlx hly hadj
        have hy₀1 : y₀ ∉ S₁ := fun h => disjoint_left.1 hd h hy₀
        have hx2 : x ∉ S₂ := fun h => disjoint_left.1 hd hx h
        have e1 := (extNbhd_eq_iff (G := G)).1 ((hc1 x hx x₀ hx₀).1 hlx) y₀ hy₀1
        have e2 := (extNbhd_eq_iff (G := G)).1 ((hc2 y hy y₀ hy₀).1 hly) x hx2
        have : G.Adj x y₀ := e1.2 hadj
        exact (e2.2 this.symm).symm
      -- the pairs of labels to join
      set ps : List (ℕ × ℕ) := ((List.range k).flatMap fun i => (List.range k).map fun j => (i, j)).filter
        (fun q => decide (∃ x ∈ S₁, ∃ y ∈ S₂, e₁.lab x = q.1 ∧ e₂.lab y = q.2 ∧ G.Adj x y))
        with hps
      have hmemps : ∀ q, q ∈ ps ↔ q.1 < k ∧ q.2 < k ∧
          ∃ x ∈ S₁, ∃ y ∈ S₂, e₁.lab x = q.1 ∧ e₂.lab y = q.2 ∧ G.Adj x y := by
        intro q
        rw [hps, List.mem_filter, List.mem_flatMap]
        simp only [List.mem_range, List.mem_map, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨i, hi, j, hj, rfl⟩, h⟩
          exact ⟨hi, hj, h⟩
        · rintro ⟨hi, hj, h⟩
          exact ⟨⟨q.1, hi, q.2, hj, rfl⟩, h⟩
      obtain ⟨hvw, hbw, hvew, hlw, hadw⟩ := CExpr.joinAll_spec u hvu hbu ps
        (fun q hq => ⟨((hmemps q).1 hq).1, ((hmemps q).1 hq).2.1⟩)
      set w := CExpr.joinAll k ps u with hw'
      have hadjw : ∀ x y, w.adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
        intro x y
        rw [hadw, hveu]
        constructor
        · rintro ((h | h) | ⟨hx, hy, hxy, q, hq, hq'⟩)
          · obtain ⟨hx, hy, hxy⟩ := (had1 x y).1 h
            exact ⟨hu ▸ mem_union_left _ hx, hu ▸ mem_union_left _ hy, hxy⟩
          · rw [had2'] at h
            obtain ⟨hx, hy, hxy⟩ := (had2 x y).1 h
            exact ⟨hu ▸ mem_union_right _ hx, hu ▸ mem_union_right _ hy, hxy⟩
          · obtain ⟨hq1, hq2, x₀, hx₀, y₀, hy₀, hl₀, hl₀', hadj₀⟩ := (hmemps q).1 hq
            refine ⟨hx, hy, ?_⟩
            have hside : ∀ z ∈ S, (z ∈ S₁ ∧ u.lab z < k) ∨ (z ∈ S₂ ∧ k ≤ u.lab z) := by
              intro z hz
              rw [← hu] at hz
              rcases mem_union.1 hz with hz | hz
              · exact Or.inl ⟨hz, by rw [hlu1 z hz]; exact hl1 z hz⟩
              · exact Or.inr ⟨hz, by rw [hlu2 z hz]; omega⟩
            rcases hq' with ⟨hlx, hly⟩ | ⟨hlx, hly⟩
            · rcases hside x hx with ⟨hx1, -⟩ | ⟨-, hkx⟩
              · rcases hside y hy with ⟨-, hky⟩ | ⟨hy2, -⟩
                · omega
                · rw [hlu1 x hx1] at hlx
                  rw [hlu2 y hy2] at hly
                  exact hcls x hx1 x₀ hx₀ y hy2 y₀ hy₀ (hlx.trans hl₀.symm)
                    (by omega) hadj₀
              · omega
            · rcases hside y hy with ⟨hy1, -⟩ | ⟨-, hky⟩
              · rcases hside x hx with ⟨-, hkx⟩ | ⟨hx2, -⟩
                · omega
                · rw [hlu1 y hy1] at hly
                  rw [hlu2 x hx2] at hlx
                  exact (hcls y hy1 x₀ hx₀ x hx2 y₀ hy₀ (hly.trans hl₀.symm)
                    (by omega) hadj₀).symm
              · omega
        · rintro ⟨hx, hy, hxy⟩
          have hne : x ≠ y := G.ne_of_adj hxy
          rw [← hu] at hx hy
          rcases mem_union.1 hx with hx1 | hx2 <;> rcases mem_union.1 hy with hy1 | hy2
          · exact Or.inl (Or.inl ((had1 x y).2 ⟨hx1, hy1, hxy⟩))
          · refine Or.inr ⟨hu ▸ hx, hu ▸ hy, hne, (e₁.lab x, e₂.lab y), ?_, Or.inl
              ⟨hlu1 x hx1, hlu2 y hy2⟩⟩
            exact (hmemps _).2 ⟨hl1 x hx1, hl2 y hy2, x, hx1, y, hy2, rfl, rfl, hxy⟩
          · refine Or.inr ⟨hu ▸ hx, hu ▸ hy, hne, (e₁.lab y, e₂.lab x), ?_, Or.inr
              ⟨hlu2 x hx2, hlu1 y hy1⟩⟩
            exact (hmemps _).2 ⟨hl1 y hy1, hl2 x hx2, y, hy1, x, hx2, rfl, rfl, hxy.symm⟩
          · exact Or.inl (Or.inr (by rw [had2']; exact (had2 x y).2 ⟨hx2, hy2, hxy⟩))
      -- merge the classes
      have hrefw : ∀ x ∈ w.verts, ∀ y ∈ w.verts, w.lab x = w.lab y →
          extNbhd G S x = extNbhd G S y := by
        intro x hx y hy hxy
        rw [hvew, hveu, ← hu] at hx hy
        rw [hlw] at hxy
        have hS1 : S₁ ⊆ S := hu ▸ subset_union_left
        have hS2 : S₂ ⊆ S := hu ▸ subset_union_right
        rcases mem_union.1 hx with hx1 | hx2 <;> rcases mem_union.1 hy with hy1 | hy2
        · rw [hlu1 x hx1, hlu1 y hy1] at hxy
          rw [extNbhd_mono_eq (G := G) hS1 x, extNbhd_mono_eq (G := G) hS1 y, (hc1 x hx1 y hy1).1 hxy]
        · rw [hlu1 x hx1, hlu2 y hy2] at hxy
          have := hl1 x hx1
          omega
        · rw [hlu2 x hx2, hlu1 y hy1] at hxy
          have := hl1 y hy1
          omega
        · rw [hlu2 x hx2, hlu2 y hy2] at hxy
          rw [extNbhd_mono_eq (G := G) hS2 x, extNbhd_mono_eq (G := G) hS2 y,
            (hc2 x hx2 y hy2).1 (by omega)]
      obtain ⟨e', h1', h2', h3', h4', h5', h6', h7'⟩ := CExpr.merge_exists (extNbhd G S) _ w rfl
        hvw hbw hrefw (by rw [hvew, hveu]; exact hw S hS)
      rw [hvew, hveu] at h3' h5' h6'
      refine ⟨e', h1', h2', h3', fun x y => by rw [h4']; exact hadjw x y, h5', h6', ?_⟩
      -- the size: one union, `k` shifts, at most `k²` joins, at most `6k` merging relabelings
      have hlen : ps.length ≤ k * k := by
        rw [hps]
        refine (List.length_filter_le _ _).trans ?_
        simp [List.length_flatMap, List.sum_replicate]
      have hlab : (w.verts.image w.lab).card ≤ 2 * k := by
        have hsub : w.verts.image w.lab ⊆ range (2 * k) := fun l hl => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
          exact mem_range.2 (CExpr.lab_lt w hbw x hx)
        simpa using card_le_card hsub
      have hfil := card_le_card (filter_subset (k ≤ ·) (w.verts.image w.lab))
      have hws : w.size = e₁.size + (e₂.size + k) + 1 + ps.length := by
        simp only [hw', hu', he₂', CExpr.joinAll_size, CExpr.size, CExpr.shiftE_size]
      have hS : S.card = S₁.card + S₂.card := by rw [← hu, card_union_of_disjoint hd]
      have hS1 : 1 ≤ S₁.card := card_pos.2 (U.isHier.nonempty S₁ h1)
      have hS2 : 1 ≤ S₂.card := card_pos.2 (U.isHier.nonempty S₂ h2)
      have hsplit : (2 * S.card - 1) * (k * k + 7 * k + 1) =
          (2 * S₁.card - 1) * (k * k + 7 * k + 1) + (2 * S₂.card - 1) * (k * k + 7 * k + 1) +
            (k * k + 7 * k + 1) := by
        rw [show 2 * S.card - 1 = (2 * S₁.card - 1) + (2 * S₂.card - 1) + 1 by omega]
        ring
      rw [hsplit]
      omega
  obtain ⟨e, hv, hb, hve, had, -, -, hsz⟩ := key univ U.isHier.top_mem
  refine ⟨e, hb, ⟨hv, hve, fun x y => by rw [had]; simp⟩, ?_⟩
  rwa [card_univ] at hsz

/-- **Proposition 2.1, second inequality.** A layout of width at most `k ≥ 1` gives a
`2k`-expression defining `G`. -/
theorem expr_of_layout {k : ℕ} (hk : 1 ≤ k) (U : Layout V) (hU : U.width G ≤ k) :
    ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G := by
  obtain ⟨e, h1, h2, -⟩ := expr_of_layout_size hk U hU
  exact ⟨e, h1, h2⟩

/-- Every layout has width at least one. -/
lemma one_le_width [Nonempty V] (U : Layout V) : 1 ≤ U.width G := by
  have h1 : 1 ≤ outCompl G univ := by
    unfold outCompl
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, image_eq_empty]
    exact univ_nonempty.ne_empty
  exact h1.trans (Finset.le_sup (f := outCompl G) U.isHier.top_mem)

lemma exists_layout [Nonempty V] : ∃ U : Layout V, U.width G = moduleWidth G := by
  obtain ⟨H, hH⟩ := IsHier.exists_isHier (univ_nonempty (α := V))
  have hne : (Set.range fun U : Layout V => U.width G).Nonempty := ⟨_, ⟨⟨H, hH⟩, rfl⟩⟩
  obtain ⟨U, hU⟩ := Nat.sInf_mem hne
  exact ⟨U, hU⟩

/-- **Proposition 2.1 (Rao).** `mw(G) ≤ cw(G) ≤ 2 mw(G)`. -/
theorem moduleWidth_le_cliqueWidth_le [Nonempty V] :
    moduleWidth G ≤ cliqueWidth G ∧ cliqueWidth G ≤ 2 * moduleWidth G := by
  obtain ⟨U, hU⟩ := exists_layout (G := G)
  have hk : 1 ≤ moduleWidth G := hU ▸ one_le_width U
  obtain ⟨e, hb, hd⟩ := expr_of_layout hk U hU.le
  have hmem : 2 * moduleWidth G ∈ {k | ∃ e : CExpr V, e.Bounded k ∧ e.Defines G} := ⟨e, hb, hd⟩
  refine ⟨?_, Nat.sInf_le hmem⟩
  obtain ⟨e', hb', hd'⟩ := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨U', hU'⟩ := layout_of_expr e' hb' hd'
  have : moduleWidth G ≤ U'.width G := by
    unfold moduleWidth
    exact Nat.sInf_le ⟨U', rfl⟩
  exact this.trans hU'

end CwApprox
