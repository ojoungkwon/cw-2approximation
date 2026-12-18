import CwApprox.Decide

/-!
# Iterative compression: the proofs of Theorems 1.1 and 1.2 (correctness)

The vertices are inserted one at a time.  A layout of `G[S]` of width at most `k` is kept as a
hierarchy `H` on the ground set `S ⊆ V` (`IsHier S H`) whose width is measured in `G[S]`
(`widthOn`).  To insert `v ∉ S`, the old root and the new leaf `v` become the two children of a
new root (`IsHier.join`); this *input layout* has width at most `2k` in `G[S ∪ {v}]`, so its
clusters have cut rank at most `2k`.  The step accepts (`StepAccepts`) if the dynamic programming
of Proposition 6.3 with `b = k`, `w = 2k` and `p = p(k, 2k)` accepts on the input layout, viewed as
a layout of the graph `G[S ∪ {v}]` on the vertex type `S ∪ {v}` (`inputH`, `indG`), with a chosen
ordering of children and class encoding (`stepOrder`, `stepEnc`).

* `stepAccepts_iff`: the step accepts if and only if `mw(G[S ∪ {v}]) ≤ k` (Theorem 1.3 and
  Proposition 6.3, via `moduleWidth_le_iff_dp`).
* `run`: the whole procedure.  At an accepted step it continues with a layout of `G[S ∪ {v}]` of
  width at most `k` (in the paper, the one returned by the search; here any such layout, chosen
  by `Classical.epsilon`).  A rejected step stops the procedure.
* `run_spec` (**Theorem 1.2**, correctness): the procedure succeeds if and only if `mw(G) ≤ k`,
  and then it returns a layout of `G` of width at most `k`.  If a step is rejected, then
  `mw(G) > k`, because module-width does not increase when passing to induced subgraphs
  (`mwOn_mono`).
* `run_cliqueWidth` (**Theorem 1.1**, correctness): if the procedure fails, then `cw(G) > k`;
  otherwise its layout gives a clique-expression of `G` with at most `2k` labels.

The counting behind the running times is in `Work.lean`; the procedure of the paper, with the
input encodings constructed explicitly and the layouts returned by the search, is `runL`
(`Paper.lean`).
-/

open Finset

namespace CwApprox

/-! ### Transporting hierarchies along embeddings -/

section Transport

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
lemma IsHier.map_emb (f : α ↪ β) {S : Finset α} {H : Finset (Finset α)} (h : IsHier S H) :
    IsHier (S.map f) (H.image (·.map f)) where
  top_mem := mem_image_of_mem _ h.top_mem
  subset_top L hL := by
    obtain ⟨L₀, hL₀, rfl⟩ := mem_image.1 hL
    exact map_subset_map.2 (h.subset_top L₀ hL₀)
  singleton_mem v hv := by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hv
    exact mem_image.2 ⟨{a}, h.singleton_mem a ha, map_singleton f a⟩
  nonempty L hL := by
    obtain ⟨L₀, hL₀, rfl⟩ := mem_image.1 hL
    exact (h.nonempty L₀ hL₀).map
  laminar L hL M hM := by
    obtain ⟨L₀, hL₀, rfl⟩ := mem_image.1 hL
    obtain ⟨M₀, hM₀, rfl⟩ := mem_image.1 hM
    rcases h.laminar L₀ hL₀ M₀ hM₀ with h1 | h1 | h1
    · exact Or.inl (map_subset_map.2 h1)
    · exact Or.inr (Or.inl (map_subset_map.2 h1))
    · exact Or.inr (Or.inr ((disjoint_map f).2 h1))
  binary L hL hc := by
    obtain ⟨L₀, hL₀, rfl⟩ := mem_image.1 hL
    rw [card_map] at hc
    obtain ⟨L₁, h1, L₂, h2, hd, hu⟩ := h.binary L₀ hL₀ hc
    exact ⟨L₁.map f, mem_image_of_mem _ h1, L₂.map f, mem_image_of_mem _ h2,
      (disjoint_map f).2 hd, by rw [← map_union, hu]⟩

omit [Fintype α] [Fintype β] in
lemma IsHier.of_map_emb (f : α ↪ β) {S : Finset α} {H : Finset (Finset α)}
    (h : IsHier (S.map f) (H.image (·.map f))) : IsHier S H where
  top_mem := by
    obtain ⟨L, hL, hLS⟩ := mem_image.1 h.top_mem
    rwa [map_inj.1 hLS] at hL
  subset_top L hL := map_subset_map.1 (h.subset_top _ (mem_image_of_mem _ hL))
  singleton_mem v hv := by
    obtain ⟨L, hL, hLv⟩ := mem_image.1 (h.singleton_mem (f v) (mem_map_of_mem f hv))
    have e : L.map f = ({v} : Finset α).map f := by rw [map_singleton]; exact hLv
    rwa [map_inj.1 e] at hL
  nonempty L hL := map_nonempty.1 (h.nonempty _ (mem_image_of_mem _ hL))
  laminar L hL M hM := by
    rcases h.laminar _ (mem_image_of_mem _ hL) _ (mem_image_of_mem _ hM) with h1 | h1 | h1
    · exact Or.inl (map_subset_map.1 h1)
    · exact Or.inr (Or.inl (map_subset_map.1 h1))
    · exact Or.inr (Or.inr ((disjoint_map f).1 h1))
  binary L hL hc := by
    obtain ⟨M₁, h1, M₂, h2, hd, hu⟩ :=
      h.binary _ (mem_image_of_mem _ hL) (by rwa [card_map])
    obtain ⟨L₁, hL₁, rfl⟩ := mem_image.1 h1
    obtain ⟨L₂, hL₂, rfl⟩ := mem_image.1 h2
    exact ⟨L₁, hL₁, L₂, hL₂, (disjoint_map f).1 hd,
      map_inj.1 (show (L₁ ∪ L₂).map f = L.map f by rw [map_union, hu])⟩

end Transport

section Induced

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma univ_map_subtype_eq (S : Finset V) :
    (univ : Finset {x // x ∈ S}).map (Function.Embedding.subtype (· ∈ S)) = S := by
  ext x
  simp

omit [Fintype V] in
/-- A hierarchy on the ground set `S ⊆ V`, as a hierarchy on the vertex type `S`. -/
lemma IsHier.toSub {S : Finset V} {H : Finset (Finset V)} (h : IsHier S H) :
    IsHier (univ : Finset {x // x ∈ S}) (H.image fun L => L.subtype (· ∈ S)) := by
  apply IsHier.of_map_emb (Function.Embedding.subtype (· ∈ S))
  have h2 : (H.image fun L => L.subtype (· ∈ S)).image
      (·.map (Function.Embedding.subtype (· ∈ S))) = H := by
    ext L
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨L₀, hL₀, rfl⟩, rfl⟩
      rw [subtype_map_of_mem (fun x hx => h.subset_top L₀ hL₀ hx)]
      exact hL₀
    · intro hL
      exact ⟨_, ⟨L, hL, rfl⟩, subtype_map_of_mem (fun x hx => h.subset_top L hL hx)⟩
  rw [univ_map_subtype_eq, h2]
  exact h

omit [Fintype V] in
/-- A hierarchy on the vertex type `S`, as a hierarchy on the ground set `S ⊆ V`. -/
lemma IsHier.ofSub {S : Finset V} {H : Finset (Finset {x // x ∈ S})} (h : IsHier univ H) :
    IsHier S (H.image (·.map (Function.Embedding.subtype (· ∈ S)))) := by
  have := h.map_emb (Function.Embedding.subtype (· ∈ S))
  rwa [univ_map_subtype_eq] at this

omit [Fintype V] in
lemma isHier_singleton (v : V) : IsHier {v} ({{v}} : Finset (Finset V)) where
  top_mem := mem_singleton_self _
  subset_top L hL := (mem_singleton.1 hL).subset
  singleton_mem x hx := by rw [mem_singleton.1 hx]; exact mem_singleton_self _
  nonempty L hL := by rw [mem_singleton.1 hL]; exact singleton_nonempty v
  laminar L hL M hM := by
    rw [mem_singleton.1 hL, mem_singleton.1 hM]
    exact Or.inl subset_rfl
  binary L hL hc := by
    rw [mem_singleton.1 hL, card_singleton] at hc
    exact absurd hc (lt_irrefl 1)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The subgraph `G[S]` induced by `S`, on the vertex type `S`. -/
def indG (S : Finset V) : SimpleGraph {x // x ∈ S} := G.comap Subtype.val

instance (S : Finset V) : DecidableRel (indG G S).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1))

instance (S : Finset V) (v : V) : Nonempty {x // x ∈ S ∪ {v}} := ⟨⟨v, by simp⟩⟩

/-- The out complexity of `L` in `G[S]`, computed in `V`. -/
def outComplOn (S L : Finset V) : ℕ := (L.image fun x => extNbhd G L x ∩ S).card

/-- The width in `G[S]` of a family of subsets of `S`. -/
def widthOn (S : Finset V) (H : Finset (Finset V)) : ℕ := H.sup (outComplOn G S)

variable {G}

lemma outCompl_indG {S : Finset V} (L' : Finset {x // x ∈ S}) :
    outCompl (indG G S) L' = outComplOn G S (L'.map (Function.Embedding.subtype (· ∈ S))) := by
  set f := Function.Embedding.subtype (· ∈ S)
  have key : ∀ a : {x // x ∈ S},
      (extNbhd (indG G S) L' a).map f = extNbhd G (L'.map f) a.1 ∩ S := by
    intro a
    ext z
    rw [mem_map, mem_inter, mem_extNbhd]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [mem_extNbhd] at hb
      exact ⟨⟨hb.1, fun h' => hb.2 ((mem_map' f).1 h')⟩, b.2⟩
    · rintro ⟨⟨hz1, hz2⟩, hz3⟩
      refine ⟨⟨z, hz3⟩, ?_, rfl⟩
      rw [mem_extNbhd]
      exact ⟨hz1, fun h' => hz2 ((mem_map' f).2 h')⟩
  have himg : (L'.image (extNbhd (indG G S) L')).image (map f) =
      (L'.map f).image fun x => extNbhd G (L'.map f) x ∩ S := by
    ext y
    simp only [mem_image, mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, (key a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, key a⟩
  unfold outCompl outComplOn
  rw [← himg, card_image_of_injective _ (map_injective f)]

lemma outCompl_subtype {S L : Finset V} (hL : L ⊆ S) :
    outCompl (indG G S) (L.subtype (· ∈ S)) = outComplOn G S L := by
  rw [outCompl_indG, subtype_map_of_mem (fun x hx => hL hx)]

lemma outComplOn_univ (L : Finset V) : outComplOn G univ L = outCompl G L := by
  simp only [outComplOn, outCompl, inter_univ]

lemma outComplOn_univ_eq : outComplOn G univ = outCompl G := funext outComplOn_univ

omit [Fintype V] in
lemma mw_congr_set {S T : Finset V} (h : S = T) {k : ℕ} :
    moduleWidth (indG G S) ≤ k ↔ moduleWidth (indG G T) ≤ k := by
  subst h; rfl

/-- Restricting to a smaller ground set does not increase out complexity. -/
lemma outComplOn_restr {S S' : Finset V} (hSS' : S ⊆ S') (L : Finset V) :
    outComplOn G S (L ∩ S) ≤ outComplOn G S' L := by
  unfold outComplOn
  have h1 : (L ∩ S).image (fun x => extNbhd G (L ∩ S) x ∩ S) =
      ((L ∩ S).image fun x => extNbhd G L x ∩ S').image (· ∩ S) := by
    rw [image_image]
    apply image_congr
    intro x _
    ext z
    simp only [Function.comp, mem_inter, mem_extNbhd]
    constructor
    · rintro ⟨⟨hxz, hz⟩, hzS⟩
      exact ⟨⟨⟨hxz, fun h => hz ⟨h, hzS⟩⟩, hSS' hzS⟩, hzS⟩
    · rintro ⟨⟨⟨hxz, hz⟩, -⟩, hzS⟩
      exact ⟨⟨hxz, fun h => hz h.1⟩, hzS⟩
  rw [h1]
  exact card_image_le.trans (card_le_card (image_subset_image inter_subset_left))

/-- Inserting a vertex at most doubles the out complexity of an old set. -/
lemma outComplOn_insert {S L : Finset V} {v : V} (hLS : L ⊆ S) (hv : v ∉ S) :
    outComplOn G (S ∪ {v}) L ≤ 2 * outComplOn G S L := by
  unfold outComplOn
  set c : V → Finset V := fun x => extNbhd G L x ∩ S with hc
  set F : Finset V × Bool → Finset V := fun q => if q.2 then q.1 ∪ {v} else q.1 with hF
  have hsub : L.image (fun x => extNbhd G L x ∩ (S ∪ {v})) ⊆
      ((L.image c) ×ˢ (univ : Finset Bool)).image F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨(c x, decide (G.Adj x v)),
      mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩, ?_⟩
    ext z
    by_cases hxv : G.Adj x v
    · simp only [hF, hc, hxv, decide_true, ↓reduceIte, mem_union, mem_inter, mem_extNbhd,
        mem_singleton]
      constructor
      · rintro (⟨⟨hxz, hzL⟩, hzS⟩ | rfl)
        · exact ⟨⟨hxz, hzL⟩, Or.inl hzS⟩
        · exact ⟨⟨hxv, fun h => hv (hLS h)⟩, Or.inr rfl⟩
      · rintro ⟨⟨hxz, hzL⟩, hzS | rfl⟩
        · exact Or.inl ⟨⟨hxz, hzL⟩, hzS⟩
        · exact Or.inr rfl
    · simp only [hF, hc, hxv, decide_false, Bool.false_eq_true, ↓reduceIte, mem_union,
        mem_inter, mem_extNbhd, mem_singleton]
      constructor
      · rintro ⟨⟨hxz, hzL⟩, hzS⟩
        exact ⟨⟨hxz, hzL⟩, Or.inl hzS⟩
      · rintro ⟨⟨hxz, hzL⟩, hzS | rfl⟩
        · exact ⟨⟨hxz, hzL⟩, hzS⟩
        · exact absurd hxz hxv
  calc (L.image fun x => extNbhd G L x ∩ (S ∪ {v})).card
      ≤ (((L.image c) ×ˢ (univ : Finset Bool)).image F).card := card_le_card hsub
    _ ≤ ((L.image c) ×ˢ (univ : Finset Bool)).card := card_image_le
    _ = 2 * (L.image c).card := by rw [card_product, card_univ, Fintype.card_bool, mul_comm]

lemma outComplOn_self (S : Finset V) : outComplOn G S S ≤ 1 := by
  unfold outComplOn
  have h0 : ∀ x, extNbhd G S x ∩ S = ∅ := by
    intro x
    ext z
    simp only [mem_inter, mem_extNbhd]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact absurd h2 h1
    · intro h
      simp at h
  calc (S.image fun x => extNbhd G S x ∩ S).card ≤ ({∅} : Finset (Finset V)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨x, -, rfl⟩ := mem_image.1 hy
        rw [h0]
        exact mem_singleton_self _
    _ = 1 := card_singleton _

lemma outComplOn_singleton (S : Finset V) (v : V) : outComplOn G S {v} ≤ 1 := by
  unfold outComplOn
  rw [image_singleton, card_singleton]

/-- The cut rank is at most the out complexity (Lemma 2.2). -/
lemma cutRank_le_outCompl {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Finset W) : cutRank G X ≤ outCompl G X := by
  classical
  unfold cutRank outCompl
  refine (rank_le_card_rows _).trans ?_
  set Φ : Finset W → ({b // b ∉ X} → ZMod 2) := fun N b => if b.1 ∈ N then 1 else 0 with hΦ
  have hsub : univ.image (cutMatrix G X).row ⊆ (X.image (extNbhd G X)).image Φ := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    refine mem_image.2 ⟨extNbhd G X a.1, mem_image_of_mem _ a.2, ?_⟩
    funext b
    simp only [hΦ, Matrix.row_apply, cutMatrix, Matrix.of_apply, mem_extNbhd]
    by_cases hab : G.Adj a b
    · simp [hab, b.2]
    · simp [hab]
  exact (card_le_card hsub).trans card_image_le

/-! ### Module-width of induced subgraphs -/

lemma moduleWidth_le_iff_layout [Nonempty V] {k : ℕ} :
    moduleWidth G ≤ k ↔ ∃ U : Layout V, U.width G ≤ k := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_layout (G := G)
    exact ⟨U, hU.le.trans h⟩
  · rintro ⟨U, hU⟩
    have hmem : U.width G ∈ Set.range fun U : Layout V => U.width G := ⟨U, rfl⟩
    exact (Nat.sInf_le hmem).trans hU

/-- `mw(G[S]) ≤ k` if and only if some hierarchy on `S` has width at most `k` in `G[S]`. -/
lemma mwOn_le_iff {S : Finset V} (hS : S.Nonempty) {k : ℕ} :
    moduleWidth (indG G S) ≤ k ↔ ∃ H, IsHier S H ∧ widthOn G S H ≤ k := by
  have : Nonempty {x // x ∈ S} := ⟨⟨_, hS.choose_spec⟩⟩
  rw [moduleWidth_le_iff_layout]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨_, U.isHier.ofSub, Finset.sup_le fun L hL => ?_⟩
    obtain ⟨L', hL', rfl⟩ := mem_image.1 hL
    rw [← outCompl_indG]
    exact (le_sup (f := outCompl (indG G S)) hL').trans hU
  · rintro ⟨H, hH, hw⟩
    refine ⟨⟨_, hH.toSub⟩, Finset.sup_le fun L' hL' => ?_⟩
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    rw [outCompl_subtype (hH.subset_top L hL)]
    exact (le_sup (f := outComplOn G S) hL).trans hw

/-- Module-width does not increase when passing to induced subgraphs. -/
lemma mwOn_mono {S S' : Finset V} (hSS' : S ⊆ S') (hS : S.Nonempty) {k : ℕ}
    (h : moduleWidth (indG G S') ≤ k) : moduleWidth (indG G S) ≤ k := by
  obtain ⟨H', hH', hw⟩ := (mwOn_le_iff (hS.mono hSS')).1 h
  refine (mwOn_le_iff hS).2 ⟨_, hH'.restrict hSS' hS, Finset.sup_le fun L hL => ?_⟩
  obtain ⟨⟨L₀, hL₀, rfl⟩, -⟩ := IsHier.mem_restr.1 hL
  exact (outComplOn_restr hSS' L₀).trans ((le_sup (f := outComplOn G S') hL₀).trans hw)

lemma mwOn_univ_le_iff [Nonempty V] {k : ℕ} :
    moduleWidth (indG G univ) ≤ k ↔ moduleWidth G ≤ k := by
  rw [mwOn_le_iff univ_nonempty, moduleWidth_le_iff_layout]
  constructor
  · rintro ⟨H, hH, hw⟩
    refine ⟨⟨H, hH⟩, ?_⟩
    simpa only [widthOn, Layout.width, outComplOn_univ_eq] using hw
  · rintro ⟨U, hU⟩
    refine ⟨U.clusters, U.isHier, ?_⟩
    simpa only [widthOn, Layout.width, outComplOn_univ_eq] using hU

/-! ### One step of the compression -/

/-- The input layout of the step inserting `v` into the layout `H` of `G[S]`: the old root and
the leaf `v` are the children of a new root.  It is a layout of the graph `G[S ∪ {v}]` on the
vertex type `S ∪ {v}`. -/
def inputH (H : Finset (Finset V)) (S : Finset V) (v : V) :
    Finset (Finset {x // x ∈ S ∪ {v}}) :=
  (IsHier.join H {{v}} S {v}).image fun L => L.subtype (· ∈ S ∪ {v})

variable {S : Finset V} {H : Finset (Finset V)} {v : V}

omit [Fintype V] in
lemma join_isHier (hH : IsHier S H) (hv : v ∉ S) :
    IsHier (S ∪ {v}) (IsHier.join H {{v}} S {v}) :=
  hH.join_spec (isHier_singleton v) (disjoint_singleton_right.2 hv)

lemma inputH_isHier (hH : IsHier S H) (hv : v ∉ S) : IsHier univ (inputH H S v) :=
  (join_isHier hH hv).toSub

/-- The input layout has width at most `2k`. -/
lemma inputH_width {k : ℕ} (hH : IsHier S H) (hv : v ∉ S) (hw : widthOn G S H ≤ k)
    (hk : 1 ≤ k) : ∀ X ∈ inputH H S v, outCompl (indG G (S ∪ {v})) X ≤ 2 * k := by
  intro X hX
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hX
  rw [outCompl_subtype ((join_isHier hH hv).subset_top L hL)]
  rcases IsHier.mem_join.1 hL with rfl | hL | hL
  · exact (outComplOn_self _).trans (by omega)
  · have h1 := outComplOn_insert (G := G) (hH.subset_top L hL) hv
    have h2 := (le_sup (f := outComplOn G S) hL).trans hw
    omega
  · rw [mem_singleton.1 hL]
    exact (outComplOn_singleton _ _).trans (by omega)

/-- **The compression step.**  For any ordering of children and any class encoding of
`G[S ∪ {v}]` on the input layout with `2k` labels, `mw(G[S ∪ {v}]) ≤ k` if and only if the
dynamic programming with `b = k` and `p = p(k, 2k)` accepts. -/
theorem compression_step {k : ℕ} [NeZero k] (hH : IsHier S H) (hv : v ∉ S)
    (hw : widthOn G S H ≤ k) {leftT : Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}}}
    (hl : OrderedChildren (inputH H S v) leftT)
    (ET : ClassEnc (indG G (S ∪ {v})) (inputH H S v) leftT (2 * k)) :
    moduleWidth (indG G (S ∪ {v})) ≤ k ↔
      ∃ σ ∈ Config.dpTab (b := k) (inputH H S v) leftT (pBound k (2 * k)) ET univ,
        Config.Accept σ := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hn : 1 < Fintype.card {x // x ∈ S ∪ {v}} := by
    rw [Fintype.card_coe, card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton]
    have := hH.S_nonempty.card_pos
    omega
  exact moduleWidth_le_iff_dp ⟨inputH H S v, inputH_isHier hH hv⟩ hl ET
    (fun X hX => (cutRank_le_outCompl _ X).trans (inputH_width hH hv hw hk X hX)) hn

lemma exists_step_encoding {k : ℕ} [NeZero k] (hH : IsHier S H) (hv : v ∉ S)
    (hw : widthOn G S H ≤ k) :
    ∃ leftT : Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}},
      OrderedChildren (inputH H S v) leftT ∧
      Nonempty (ClassEnc (indG G (S ∪ {v})) (inputH H S v) leftT (2 * k)) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  obtain ⟨leftT, hl⟩ := exists_orderedChildren (inputH_isHier hH hv)
  exact ⟨leftT, hl, (width_le_iff_classEnc (G := indG G (S ∪ {v})) (inputH_isHier hH hv) hl
    (by omega)).1 (inputH_width hH hv hw hk)⟩

/-- The ordering of the children of the input layout used at the step (any ordering will do). -/
noncomputable def stepOrder (H : Finset (Finset V)) (S : Finset V) (v : V) :
    Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}} :=
  Classical.epsilon fun l => OrderedChildren (inputH H S v) l

lemma stepOrder_spec (hH : IsHier S H) (hv : v ∉ S) :
    OrderedChildren (inputH H S v) (stepOrder H S v) :=
  Classical.epsilon_spec (exists_orderedChildren (inputH_isHier hH hv))

variable (G) in
open Classical in
/-- The class encoding of `G[S ∪ {v}]` with `2k` labels on the input layout used at the step
(any encoding will do; one exists by Lemma 6.2, `exists_step_encoding`). -/
noncomputable def stepEnc (k : ℕ) (S : Finset V) (H : Finset (Finset V)) (v : V) :
    Option (ClassEnc (indG G (S ∪ {v})) (inputH H S v) (stepOrder H S v) (2 * k)) :=
  if h : Nonempty (ClassEnc (indG G (S ∪ {v})) (inputH H S v) (stepOrder H S v) (2 * k)) then
    some h.some
  else none

variable (G) in
/-- The step inserting `v` accepts: the dynamic programming of Proposition 6.3 with `b = k`,
`w = 2k` and `p = p(k, 2k)` accepts on the input layout, with the chosen ordering of children and
class encoding (by `compression_step` the answer does not depend on these choices). -/
def StepAccepts (k : ℕ) [NeZero k] (S : Finset V) (H : Finset (Finset V)) (v : V) : Prop :=
  ∃ ET, stepEnc G k S H v = some ET ∧
    ∃ σ ∈ Config.dpTab (b := k) (inputH H S v) (stepOrder H S v) (pBound k (2 * k)) ET univ,
      Config.Accept σ

lemma stepEnc_eq_some {k : ℕ} [NeZero k] (hH : IsHier S H) (hv : v ∉ S)
    (hw : widthOn G S H ≤ k) : ∃ ET, stepEnc G k S H v = some ET := by
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hne : Nonempty (ClassEnc (indG G (S ∪ {v})) (inputH H S v) (stepOrder H S v) (2 * k)) :=
    (width_le_iff_classEnc (G := indG G (S ∪ {v})) (inputH_isHier hH hv) (stepOrder_spec hH hv)
      (by omega)).1 (inputH_width hH hv hw hk)
  exact ⟨hne.some, by simp only [stepEnc, dite_eq_left hne]⟩

lemma stepAccepts_iff {k : ℕ} [NeZero k] (hH : IsHier S H) (hv : v ∉ S)
    (hw : widthOn G S H ≤ k) :
    StepAccepts G k S H v ↔ moduleWidth (indG G (S ∪ {v})) ≤ k := by
  obtain ⟨ET₀, hET₀⟩ := stepEnc_eq_some (G := G) hH hv hw
  constructor
  · rintro ⟨ET, hET, hacc⟩
    rw [hET₀] at hET
    obtain rfl := Option.some.inj hET
    exact (compression_step hH hv hw (stepOrder_spec hH hv) ET₀).2 hacc
  · intro h
    exact ⟨ET₀, hET₀, (compression_step hH hv hw (stepOrder_spec hH hv) ET₀).1 h⟩

/-! ### The whole procedure -/

variable (G) in
open Classical in
/-- The procedure from the layout `H` of `G[S]`, inserting the vertices of `rest` in order. -/
noncomputable def runFrom (k : ℕ) [NeZero k] :
    Finset V → Finset (Finset V) → List V → Option (Finset (Finset V))
  | _, H, [] => some H
  | S, H, v :: rest =>
    if StepAccepts G k S H v then
      runFrom k (S ∪ {v})
        (Classical.epsilon fun H' => IsHier (S ∪ {v}) H' ∧ widthOn G (S ∪ {v}) H' ≤ k) rest
    else none

variable (G) in
/-- **The algorithm of Theorem 1.2** (without running times): insert the vertices in the order
`vs`, starting from the one-vertex layout. -/
noncomputable def run (k : ℕ) [NeZero k] : List V → Option (Finset (Finset V))
  | [] => none
  | v :: rest => runFrom G k {v} {{v}} rest

theorem runFrom_spec {k : ℕ} [NeZero k] :
    ∀ (rest : List V) (S : Finset V) (H : Finset (Finset V)), IsHier S H →
      widthOn G S H ≤ k → rest.Nodup → (∀ x ∈ rest, x ∉ S) →
      ((runFrom G k S H rest).isSome ↔ moduleWidth (indG G (S ∪ rest.toFinset)) ≤ k) ∧
      ∀ H', runFrom G k S H rest = some H' →
        IsHier (S ∪ rest.toFinset) H' ∧ widthOn G (S ∪ rest.toFinset) H' ≤ k
  | [], S, H, hH, hw, _, _ => by
    have hS : S ∪ ([] : List V).toFinset = S := by simp
    refine ⟨?_, fun H' e => ?_⟩
    · simp only [runFrom, Option.isSome_some, true_iff]
      exact (mw_congr_set hS).2 ((mwOn_le_iff hH.S_nonempty).2 ⟨H, hH, hw⟩)
    · simp only [runFrom, Option.some.injEq] at e
      rw [hS, ← e]
      exact ⟨hH, hw⟩
  | v :: rest, S, H, hH, hw, hnd, hdisj => by
    have hv : v ∉ S := hdisj v List.mem_cons_self
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    have hS' : S ∪ (v :: rest).toFinset = (S ∪ {v}) ∪ rest.toFinset := by
      ext x
      simp only [mem_union, List.mem_toFinset, List.mem_cons, mem_singleton]
      tauto
    by_cases hacc : StepAccepts G k S H v
    · have hmw := (stepAccepts_iff hH hv hw).1 hacc
      have hex := (mwOn_le_iff (hH.S_nonempty.mono subset_union_left)).1 hmw
      have hε := Classical.epsilon_spec hex
      have ih := runFrom_spec rest (S ∪ {v}) _ hε.1 hε.2 hnd' (fun x hx hx' => by
        rcases mem_union.1 hx' with h | h
        · exact hdisj x (List.mem_cons_of_mem v hx) h
        · exact hvr (mem_singleton.1 h ▸ hx))
      simp only [runFrom, ite_eq_left hacc]
      rw [mw_congr_set hS', hS']
      exact ih
    · simp only [runFrom, ite_eq_right hacc, Option.isSome_none, Bool.false_eq_true, false_iff,
        reduceCtorEq, false_implies, implies_true, and_true]
      intro h
      rw [mw_congr_set hS'] at h
      exact hacc ((stepAccepts_iff hH hv hw).2
        (mwOn_mono subset_union_left (hH.S_nonempty.mono subset_union_left) h))

/-- **Theorem 1.2 (correctness).**  For any ordering `vs` of the vertices, the procedure
succeeds if and only if `mw(G) ≤ k`, and then it returns a layout of `G` of width at most `k`. -/
theorem run_spec [Nonempty V] {k : ℕ} [NeZero k] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    ((run G k vs).isSome ↔ moduleWidth G ≤ k) ∧
      ∀ H, run G k vs = some H → ∃ U : Layout V, U.clusters = H ∧ U.width G ≤ k := by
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
    have key0 := runFrom_spec (G := G) (k := k) rest {v} {{v}}
    have key := key0 (isHier_singleton v) hw hnd' hdisj
    have huniv : ({v} : Finset V) ∪ rest.toFinset = univ := by
      ext x
      simp only [mem_union, mem_singleton, List.mem_toFinset, mem_univ, iff_true]
      rcases List.mem_cons.1 (hall x) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [huniv, mwOn_univ_le_iff] at key
    refine ⟨key.1, fun H hH => ?_⟩
    obtain ⟨hH', hw'⟩ := key.2 H hH
    refine ⟨⟨H, hH'⟩, rfl, ?_⟩
    simpa only [widthOn, Layout.width, outComplOn_univ_eq] using hw'

/-- **Theorem 1.1 (correctness).**  If the procedure fails, then `cw(G) > k`; otherwise its
layout gives a clique-expression of `G` with at most `2k` labels (Proposition 2.1). -/
theorem run_cliqueWidth [Nonempty V] {k : ℕ} [NeZero k] {vs : List V} (hnd : vs.Nodup)
    (hall : ∀ x, x ∈ vs) :
    (run G k vs = none → k < cliqueWidth G) ∧
      ∀ H, run G k vs = some H → ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G ∧
        e.size ≤ (2 * Fintype.card V - 1) * (k * k + 7 * k + 1) := by
  obtain ⟨h1, h2⟩ := run_spec (G := G) (k := k) hnd hall
  refine ⟨fun hnone => ?_, fun H hH => ?_⟩
  · have hmw : ¬ moduleWidth G ≤ k := fun h => by
      have := h1.2 h
      rw [hnone] at this
      exact absurd this (by simp)
    exact lt_of_lt_of_le (not_le.1 hmw) (moduleWidth_le_cliqueWidth_le (G := G)).1
  · obtain ⟨U, -, hU⟩ := h2 H hH
    exact expr_of_layout_size (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)) U hU

end Induced

end CwApprox
