import CwApprox.MergeCost

/-!
# The algorithm of Theorem 1.2 as in the paper

`run` (`Compress.lean`) chooses the input encoding of each step and the next layout by existence.
Here the procedure is the paper's (proof of Theorem 1.2):

* the state (`LEnc`) is a layout of `G[S]` of width at most `k` with an ordering of children and
  a class encoding of `G[S]` on it with `k` labels;
* the input encoding of a step is constructed from it (`extEnc`): an old vertex `x` with label
  `a` gets the label `(a, ε)`, `ε = [x ∼ v]`; old class maps act on the first coordinate and old
  tables read the first coordinates; the new root reads the second coordinate on the old side
  and sends every label to one label; the new leaf gets any label.  It has
  `(2i + 1)(4k + 4k²) + (i + 1) = O(k² i)` entries at step `i` (`inEnc_entries`);
* after an accepting step, the next state is the layout represented by good choices found by the
  search, with the class encoding of Proposition 6.3 (`LEnc.next`: `dp_accept`,
  `Good.classEnc`; the choice among the good choices is `Classical.choose`).

`runL_spec` and `runL_cliqueWidth` are Theorems 1.2 and 1.1 for this procedure, and
`runWorkL_le` bounds the combinations enumerated by its dynamic programming by
`n² 2^{34·10¹² k¹⁰}`.

The transports `ClassEnc.toSub`, `ClassEnc.ofSub` move class encodings between the ground set
`S ⊆ V` and the vertex type `{x // x ∈ S}` of `G[S]`.
-/

open Finset

set_option synthInstance.maxSize 4096

namespace CwApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Class encodings on a ground set and on the vertex type of `G[S]` -/

section Transport

variable {S : Finset V}

omit [Fintype V] in
lemma subtype_map_emb (T : Finset {x // x ∈ S}) :
    (T.map (Function.Embedding.subtype (· ∈ S))).subtype (· ∈ S) = T := by
  ext x
  rw [mem_subtype, mem_map]
  constructor
  · rintro ⟨a, ha, hax⟩
    rwa [← Subtype.ext hax]
  · intro hx
    exact ⟨x, hx, rfl⟩

omit [Fintype V] in
lemma map_emb_subtype {L : Finset V} (hL : L ⊆ S) :
    (L.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = L :=
  subtype_map_of_mem fun _ hx => hL hx

/-- The ordering of children on the vertex type `S`, from one on the ground set `S`. -/
def subLeft (S : Finset V) (left : Finset V → Finset V) (T : Finset {x // x ∈ S}) :
    Finset {x // x ∈ S} :=
  (left (T.map (Function.Embedding.subtype (· ∈ S)))).subtype (· ∈ S)

/-- The ordering of children on the ground set `S`, from one on the vertex type `S`. -/
def liftLeft (S : Finset V) (l : Finset {x // x ∈ S} → Finset {x // x ∈ S}) (L : Finset V) :
    Finset V :=
  (l (L.subtype (· ∈ S))).map (Function.Embedding.subtype (· ∈ S))

omit [Fintype V] in
lemma OrderedChildren.toSub {H : Finset (Finset V)} {left : Finset V → Finset V}
    (hH : IsHier S H) (hl : OrderedChildren H left) :
    OrderedChildren (H.image fun L => L.subtype (· ∈ S)) (subLeft S left) := by
  intro T hT hc
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hT
  have hLS := hH.subset_top L hL
  have hmap := map_emb_subtype hLS
  have hcard : (L.subtype (· ∈ S)).card = L.card := by
    rw [← card_map (Function.Embedding.subtype (· ∈ S)), hmap]
  rw [hcard] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl L hL hc
  have hl' : subLeft S left (L.subtype (· ∈ S)) = (left L).subtype (· ∈ S) := by
    rw [subLeft, hmap]
  have hsd : L.subtype (· ∈ S) \ (left L).subtype (· ∈ S) = (L \ left L).subtype (· ∈ S) := by
    ext x
    simp only [mem_sdiff, mem_subtype]
  rw [hl', hsd]
  refine ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2, subtype_mono h3, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h4
    exact ⟨⟨x, hLS (h3 hx)⟩, mem_subtype.2 hx⟩
  · obtain ⟨x, hx⟩ := h5
    exact ⟨⟨x, hLS (mem_sdiff.1 hx).1⟩, mem_subtype.2 hx⟩

omit [Fintype V] in
lemma OrderedChildren.ofSub {Hs : Finset (Finset {x // x ∈ S})}
    {l : Finset {x // x ∈ S} → Finset {x // x ∈ S}} (hl : OrderedChildren Hs l) :
    OrderedChildren (Hs.image (·.map (Function.Embedding.subtype (· ∈ S)))) (liftLeft S l) := by
  intro L hL hc
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
  rw [card_map] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl T hT hc
  have hl' : liftLeft S l (T.map (Function.Embedding.subtype (· ∈ S))) =
      (l T).map (Function.Embedding.subtype (· ∈ S)) := by
    rw [liftLeft, subtype_map_emb]
  rw [hl', ← map_sdiff]
  exact ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2, map_subset_map.2 h3, h4.map, h5.map⟩

/-- A class encoding of `G` on a layout of the ground set `S`, as a class encoding of `G[S]`. -/
def ClassEnc.toSub {H : Finset (Finset V)} {left : Finset V → Finset V} {w : ℕ}
    (hH : IsHier S H) (hl : OrderedChildren H left) (E : ClassEnc G H left w) :
    ClassEnc (indG G S) (H.image fun L => L.subtype (· ∈ S)) (subLeft S left) w where
  lab T x := E.lab (T.map (Function.Embedding.subtype (· ∈ S))) x.1
  φ T := E.φ (T.map (Function.Embedding.subtype (· ∈ S)))
  M T := E.M (T.map (Function.Embedding.subtype (· ∈ S)))
  cons := by
    intro T hT hc x hx
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hT
    have hLS := hH.subset_top L hL
    have hmap := map_emb_subtype hLS
    have hcard : 1 < L.card := by
      rwa [← card_map (Function.Embedding.subtype (· ∈ S)), hmap] at hc
    have hxL : x.1 ∈ L := mem_subtype.1 hx
    have hlL : left L ⊆ L := (hl L hL hcard).2.2.1
    have hleft : (subLeft S left (L.subtype (· ∈ S))).map (Function.Embedding.subtype (· ∈ S)) =
        left L := by
      rw [subLeft, hmap, map_emb_subtype (hlL.trans hLS)]
    have hmem : x ∈ subLeft S left (L.subtype (· ∈ S)) ↔ x.1 ∈ left L := by
      rw [subLeft, hmap, mem_subtype]
    have hch : (childOf (subLeft S left) (L.subtype (· ∈ S)) x).map
        (Function.Embedding.subtype (· ∈ S)) = childOf left L x.1 := by
      unfold childOf
      by_cases hxl : x.1 ∈ left L
      · rw [ite_eq_left (hmem.2 hxl), ite_eq_left hxl, hleft]
      · rw [ite_eq_right (fun h => hxl (hmem.1 h)), ite_eq_right hxl, map_sdiff, hmap, hleft]
    simp only [hmap, hch]
    rw [E.cons L hL hcard x.1 hxL, decide_eq_decide.2 hmem]
  edges := by
    intro T hT hc x hx y hy
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hT
    have hLS := hH.subset_top L hL
    have hmap := map_emb_subtype hLS
    have hcard : 1 < L.card := by
      rwa [← card_map (Function.Embedding.subtype (· ∈ S)), hmap] at hc
    have hlL : left L ⊆ L := (hl L hL hcard).2.2.1
    have hleft : (subLeft S left (L.subtype (· ∈ S))).map (Function.Embedding.subtype (· ∈ S)) =
        left L := by
      rw [subLeft, hmap, map_emb_subtype (hlL.trans hLS)]
    have hmem : ∀ z, z ∈ subLeft S left (L.subtype (· ∈ S)) ↔ z.1 ∈ left L := fun z => by
      rw [subLeft, hmap, mem_subtype]
    have hsd : (L.subtype (· ∈ S) \ subLeft S left (L.subtype (· ∈ S))).map
        (Function.Embedding.subtype (· ∈ S)) = L \ left L := by
      rw [map_sdiff, hmap, hleft]
    have hyl : y.1 ∈ L \ left L := by
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      exact mem_sdiff.2 ⟨mem_subtype.1 hy1, fun h => hy2 ((hmem y).2 h)⟩
    simp only [hmap, hleft, hsd]
    exact E.edges L hL hcard x.1 ((hmem x).1 hx) y.1 hyl

omit [Fintype V] in
lemma mem_liftLeft {l : Finset {x // x ∈ S} → Finset {x // x ∈ S}} {T : Finset {x // x ∈ S}}
    {x : V} (hxS : x ∈ S) :
    x ∈ liftLeft S l (T.map (Function.Embedding.subtype (· ∈ S))) ↔
      (⟨x, hxS⟩ : {x // x ∈ S}) ∈ l T := by
  rw [liftLeft, subtype_map_emb, mem_map]
  constructor
  · rintro ⟨a, ha, hax⟩
    rwa [← Subtype.ext (show a.1 = (⟨x, hxS⟩ : {x // x ∈ S}).1 from hax)]
  · intro h
    exact ⟨_, h, rfl⟩

omit [Fintype V] in
lemma childOf_liftLeft {l : Finset {x // x ∈ S} → Finset {x // x ∈ S}}
    {T : Finset {x // x ∈ S}} {x : V} (hxS : x ∈ S) :
    (childOf (liftLeft S l) (T.map (Function.Embedding.subtype (· ∈ S))) x).subtype (· ∈ S) =
      childOf l T ⟨x, hxS⟩ := by
  unfold childOf
  by_cases h : (⟨x, hxS⟩ : {x // x ∈ S}) ∈ l T
  · rw [ite_eq_left ((mem_liftLeft hxS).2 h), ite_eq_left h, liftLeft, subtype_map_emb,
      subtype_map_emb]
  · rw [ite_eq_right (fun h' => h ((mem_liftLeft hxS).1 h')), ite_eq_right h, liftLeft,
      subtype_map_emb, ← map_sdiff, subtype_map_emb]

/-- A class encoding of `G[S]`, as a class encoding of `G` on a layout of the ground set `S`. -/
def ClassEnc.ofSub {Hs : Finset (Finset {x // x ∈ S})}
    {l : Finset {x // x ∈ S} → Finset {x // x ∈ S}} {w : ℕ} [NeZero w]
    (E : ClassEnc (indG G S) Hs l w) :
    ClassEnc G (Hs.image (·.map (Function.Embedding.subtype (· ∈ S)))) (liftLeft S l) w where
  lab L x := if hx : x ∈ S then E.lab (L.subtype (· ∈ S)) ⟨x, hx⟩ else ⟨0, NeZero.pos w⟩
  φ L := E.φ (L.subtype (· ∈ S))
  M L := E.M (L.subtype (· ∈ S))
  cons := by
    intro L hL hc x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
    rw [card_map] at hc
    obtain ⟨a, ha, hax⟩ := mem_map.1 hx
    have hxS : x ∈ S := hax ▸ a.2
    have haT : (⟨x, hxS⟩ : {x // x ∈ S}) ∈ T := by
      rwa [← Subtype.ext (show a.1 = (⟨x, hxS⟩ : {x // x ∈ S}).1 from hax)]
    have hch := childOf_liftLeft (l := l) (T := T) hxS
    simp only [dite_eq_left hxS, subtype_map_emb, hch]
    rw [E.cons T hT hc ⟨x, hxS⟩ haT, decide_eq_decide.2 (mem_liftLeft hxS)]
  edges := by
    intro L hL hc x hx y hy
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
    rw [card_map] at hc
    have hl' : liftLeft S l (T.map (Function.Embedding.subtype (· ∈ S))) =
        (l T).map (Function.Embedding.subtype (· ∈ S)) := by
      rw [liftLeft, subtype_map_emb]
    rw [hl'] at hx hy ⊢
    rw [← map_sdiff] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨a', ha', rfl⟩ := mem_map.1 hy
    simp only [Function.Embedding.coe_subtype, dite_eq_left a.2, dite_eq_left a'.2,
      subtype_map_emb]
    exact E.edges T hT hc a ha a' ha'

end Transport

/-! ### The input encoding of a compression step -/

namespace PaperEnc

variable {k : ℕ} [NeZero k]

/-- The label `(a, ε)` with `2k` labels. -/
def pairLab (a : Fin k) (ε : Bool) : Fin (2 * k) :=
  ⟨a.1 + if ε then k else 0, by have := a.2; split_ifs <;> omega⟩

/-- The first coordinate of a label. -/
def labFst (ℓ : Fin (2 * k)) : Fin k := ⟨ℓ.1 % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- The second coordinate of a label. -/
def labSnd (ℓ : Fin (2 * k)) : Bool := decide (k ≤ ℓ.1)

/-- A fixed label. -/
def lab0 : Fin (2 * k) := ⟨0, by have := NeZero.pos k; omega⟩

@[simp] lemma labFst_pair (a : Fin k) (ε : Bool) : labFst (pairLab a ε) = a := by
  apply Fin.ext
  cases ε <;> simp [labFst, pairLab, Nat.mod_eq_of_lt a.2]

omit [NeZero k] in
@[simp] lemma labSnd_pair (a : Fin k) (ε : Bool) : labSnd (pairLab a ε) = ε := by
  have := a.2
  cases ε <;> simp [labSnd, pairLab]

end PaperEnc

open PaperEnc

/-- The ordering of the children of the input layout: the old root on the left. -/
def joinLeft (S : Finset V) (v : V) (left : Finset V → Finset V) (L : Finset V) : Finset V :=
  if L = S ∪ {v} then S else left L

section Extend

variable {S : Finset V} {H : Finset (Finset V)} {left : Finset V → Finset V} {v : V}

omit [Fintype V] in
lemma union_singleton_sdiff (hv : v ∉ S) : (S ∪ {v}) \ S = {v} := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl, hv⟩

omit [Fintype V] in
lemma ne_root_of_mem (hH : IsHier S H) (hv : v ∉ S) {L : Finset V} (hL : L ∈ H) :
    L ≠ S ∪ {v} ∧ L ≠ {v} := by
  have hLS := hH.subset_top L hL
  exact ⟨fun e => hv (hLS (e ▸ mem_union_right _ (mem_singleton_self v))),
    fun e => hv (hLS (e ▸ mem_singleton_self v))⟩

omit [Fintype V] in
lemma joinLeft_ordered (hH : IsHier S H) (hl : OrderedChildren H left) (hv : v ∉ S) :
    OrderedChildren (IsHier.join H {{v}} S {v}) (joinLeft S v left) := by
  intro L hL hc
  rcases IsHier.mem_join.1 hL with rfl | hLH | hLv
  · rw [joinLeft, ite_eq_left rfl, union_singleton_sdiff hv]
    exact ⟨IsHier.mem_join.2 (Or.inr (Or.inl hH.top_mem)),
      IsHier.mem_join.2 (Or.inr (Or.inr (mem_singleton_self _))), subset_union_left,
      hH.S_nonempty, singleton_nonempty v⟩
  · rw [joinLeft, ite_eq_right (ne_root_of_mem hH hv hLH).1]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl L hLH hc
    exact ⟨IsHier.mem_join.2 (Or.inr (Or.inl h1)), IsHier.mem_join.2 (Or.inr (Or.inl h2)), h3,
      h4, h5⟩
  · rw [mem_singleton.1 hLv, card_singleton] at hc
    omega

variable {k : ℕ} [NeZero k]

/-- **The input encoding of a compression step (proof of Theorem 1.2).**  From a class encoding
of `G[S]` with `k` labels on `H`: an old vertex `x` with label `a` gets `(a, [x ∼ v])`; old class
maps act on the first coordinate and old tables read the first coordinates; the new root reads
the second coordinate on the old side and sends every label to one label; the new leaf gets any
label. -/
def extEnc (hH : IsHier S H) (hl : OrderedChildren H left) (hv : v ∉ S)
    (E : ClassEnc G H left k) :
    ClassEnc G (IsHier.join H {{v}} S {v}) (joinLeft S v left) (2 * k) where
  lab L x := if L = S ∪ {v} ∨ L = {v} then lab0 else pairLab (E.lab L x) (decide (G.Adj x v))
  φ L c ℓ := if L = S ∪ {v} then lab0 else pairLab (E.φ L c (labFst ℓ)) (labSnd ℓ)
  M L ℓ ℓ' := if L = S ∪ {v} then labSnd ℓ else E.M L (labFst ℓ) (labFst ℓ')
  cons := by
    intro L hL hc x hx
    rcases IsHier.mem_join.1 hL with rfl | hLH | hLv
    · simp only [true_or, ite_true]
    · obtain ⟨hne, hnv⟩ := ne_root_of_mem hH hv hLH
      obtain ⟨h1, h2, -, -, -⟩ := hl L hLH hc
      have hjl : joinLeft S v left L = left L := by rw [joinLeft, ite_eq_right hne]
      have hch : childOf (joinLeft S v left) L x = childOf left L x := by
        simp only [childOf, hjl]
      have hchH : childOf left L x ∈ H := by
        unfold childOf
        split_ifs
        · exact h1
        · exact h2
      obtain ⟨hcne, hcnv⟩ := ne_root_of_mem hH hv hchH
      rw [hch, hjl]
      simp only [hne, hnv, hcne, hcnv, or_self, ite_false, labFst_pair, labSnd_pair]
      rw [E.cons L hLH hc x hx]
    · rw [mem_singleton.1 hLv, card_singleton] at hc
      omega
  edges := by
    intro L hL hc x hx y hy
    rcases IsHier.mem_join.1 hL with rfl | hLH | hLv
    · have hjl : joinLeft S v left (S ∪ {v}) = S := by rw [joinLeft, ite_eq_left rfl]
      rw [hjl] at hx hy ⊢
      rw [union_singleton_sdiff hv] at hy ⊢
      rw [mem_singleton.1 hy]
      obtain ⟨hSne, hSnv⟩ := ne_root_of_mem hH hv hH.top_mem
      simp only [hSne, hSnv, or_self, ite_false, ite_true, or_true, labSnd_pair,
        decide_eq_true_eq]
    · obtain ⟨hne, -⟩ := ne_root_of_mem hH hv hLH
      obtain ⟨h1, h2, -, -, -⟩ := hl L hLH hc
      have hjl : joinLeft S v left L = left L := by rw [joinLeft, ite_eq_right hne]
      rw [hjl] at hx hy ⊢
      obtain ⟨hlne, hlnv⟩ := ne_root_of_mem hH hv h1
      obtain ⟨hrne, hrnv⟩ := ne_root_of_mem hH hv h2
      simp only [hne, hlne, hlnv, hrne, hrnv, or_self, ite_false, labFst_pair]
      exact E.edges L hLH hc x hx y hy
    · rw [mem_singleton.1 hLv, card_singleton] at hc
      omega

/-- The ordering of the children of the input layout, on the vertex type `S ∪ {v}`. -/
def inLeft (S : Finset V) (v : V) (left : Finset V → Finset V) :
    Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}} :=
  subLeft (S ∪ {v}) (joinLeft S v left)

lemma inLeft_spec (hH : IsHier S H) (hl : OrderedChildren H left) (hv : v ∉ S) :
    OrderedChildren (inputH H S v) (inLeft S v left) :=
  OrderedChildren.toSub (join_isHier hH hv) (joinLeft_ordered hH hl hv)

/-- **The input encoding of a compression step**, as a class encoding of `G[S ∪ {v}]` on the
input layout with `2k` labels. -/
def inEnc (hH : IsHier S H) (hl : OrderedChildren H left) (hv : v ∉ S)
    (E : ClassEnc G H left k) :
    ClassEnc (indG G (S ∪ {v})) (inputH H S v) (inLeft S v left) (2 * k) :=
  (extEnc hH hl hv E).toSub (join_isHier hH hv) (joinLeft_ordered hH hl hv)

/-- The number of entries of a class encoding with `w` labels on a layout with `N` nodes and `m`
leaves: two class maps with `w` entries and a table with `w²` entries per node, a label per
leaf. -/
def encEntries (N m w : ℕ) : ℕ := N * (2 * w + w * w) + m

omit [DecidableRel G.Adj] [NeZero k] in
/-- **The size of the input encoding (proof of Theorem 1.2).**  At the step inserting the
`(i + 1)`-st vertex the input encoding has `O(k² i)` entries. -/
theorem inEnc_entries (hH : IsHier S H) (hv : v ∉ S) :
    encEntries (inputH H S v).card (S ∪ {v}).card (2 * k) ≤ 9 * (S.card + 1) * (k + 1) ^ 2 := by
  have h1 := card_inputH_le hH hv
  rw [card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton]
  unfold encEntries
  calc (inputH H S v).card * (2 * (2 * k) + 2 * k * (2 * k)) + (S.card + 1)
      ≤ (2 * S.card + 1) * (2 * (2 * k) + 2 * k * (2 * k)) + (S.card + 1) := by gcongr
    _ ≤ 9 * (S.card + 1) * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (S.card * k)]

end Extend

/-! ### The procedure -/

section Run

lemma widthOn_ofSub {S' : Finset V} {Hs : Finset (Finset {x // x ∈ S'})} {k : ℕ}
    (h : ∀ T ∈ Hs, outCompl (indG G S') T ≤ k) :
    widthOn G S' (Hs.image (·.map (Function.Embedding.subtype (· ∈ S')))) ≤ k := by
  rw [widthOn]
  refine Finset.sup_le fun L hL => ?_
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
  rw [← outCompl_indG]
  exact h T hT

variable (G) in
/-- The state of the procedure of Theorem 1.2: a layout of `G[S]` of width at most `k`, with an
ordering of children and a class encoding of `G[S]` on it with `k` labels. -/
structure LEnc (k : ℕ) where
  /-- The vertices inserted so far. -/
  S : Finset V
  /-- The layout of `G[S]`. -/
  H : Finset (Finset V)
  /-- Its ordering of children. -/
  left : Finset V → Finset V
  hH : IsHier S H
  hl : OrderedChildren H left
  hw : widthOn G S H ≤ k
  /-- The class encoding of `G[S]` with `k` labels. -/
  E : ClassEnc G H left k

namespace LEnc

variable {k : ℕ} [NeZero k] (s : LEnc G k) {v : V}

/-- The step inserting `v` accepts: the dynamic programming with `b = k`, `w = 2k` and
`p = p(k, 2k)` accepts on the input layout with the input encoding `inEnc`. -/
def Accepts (hv : v ∉ s.S) : Prop :=
  ∃ σ ∈ Config.dpTab (b := k) (inputH s.H s.S v) (inLeft s.S v s.left) (pBound k (2 * k))
    (inEnc s.hH s.hl hv s.E) univ, Config.Accept σ

lemma accepts_iff (hv : v ∉ s.S) : s.Accepts hv ↔ moduleWidth (indG G (s.S ∪ {v})) ≤ k :=
  (compression_step s.hH hv s.hw (inLeft_spec s.hH s.hl hv) (inEnc s.hH s.hl hv s.E)).symm

lemma exists_good (hv : v ∉ s.S) (hacc : s.Accepts hv) :
    ∃ χ : Config {x // x ∈ s.S ∪ {v}} k, ∃ ρ,
      χ.Good (inputH s.H s.S v) (pBound k (2 * k)) ρ ∧ NoBadWalk (inEnc s.hH s.hl hv s.E) χ := by
  have hT := inputH_isHier s.hH hv
  have hl := inLeft_spec s.hH s.hl hv
  obtain ⟨σ, hσ, hA⟩ := hacc
  rw [Config.dpTab_eq (inEnc s.hH s.hl hv s.E) hT hl univ hT.top_mem] at hσ
  exact (Config.dp_accept (inEnc s.hH s.hl hv s.E) hT hl).1 ⟨σ, hσ, hA⟩

omit [NeZero k] in
lemma card_gt (hv : v ∉ s.S) : 1 < Fintype.card {x // x ∈ s.S ∪ {v}} := by
  rw [Fintype.card_coe, card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton]
  have := s.hH.S_nonempty.card_pos
  omega

/-- **The layout returned by an accepting step**: the layout represented by good choices found
by the search (`dp_accept`; any of them, by `Classical.choose`), with the class encoding of
`G[S ∪ {v}]` on it with `k` labels (`Good.classEnc`). -/
noncomputable def next (hv : v ∉ s.S) (hacc : s.Accepts hv) : LEnc G k :=
  have hex := s.exists_good hv hacc
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hT := inputH_isHier s.hH hv
  have hdef := (hspec.1.noBadWalk_iff hT (inLeft_spec s.hH s.hl hv) (inEnc s.hH s.hl hv s.E)
    (s.card_gt hv)).1 hspec.2
  { S := s.S ∪ {v}
    H := ((Classical.choose hex).clusters (inputH s.H s.S v) (pBound k (2 * k))).image
      (·.map (Function.Embedding.subtype (· ∈ s.S ∪ {v})))
    left := liftLeft (s.S ∪ {v}) ((Classical.choose hex).leftOf (inputH s.H s.S v))
    hH := (hspec.1.isHier hT).ofSub
    hl := (hspec.1.orderedChildren hT).ofSub
    hw := widthOn_ofSub fun _ hTm =>
      (Finset.le_sup (f := outCompl (indG G (s.S ∪ {v}))) hTm).trans
        (hspec.1.width_le hT (NeZero.pos k) (indG G (s.S ∪ {v})) hdef)
    E := (hspec.1.classEnc hT (NeZero.pos k) (indG G (s.S ∪ {v})) hdef).ofSub }

@[simp] lemma next_S (hv : v ∉ s.S) (hacc : s.Accepts hv) : (s.next hv hacc).S = s.S ∪ {v} :=
  rfl

open Classical in
/-- One step of the procedure: reject if the dynamic programming rejects, otherwise continue
with the layout returned by the search. -/
noncomputable def step (v : V) : Option (LEnc G k) :=
  if hv : v ∉ s.S then (if hacc : s.Accepts hv then some (s.next hv hacc) else none) else none

lemma step_eq_some (hv : v ∉ s.S) (hacc : s.Accepts hv) : s.step v = some (s.next hv hacc) := by
  rw [step, dite_eq_left hv, dite_eq_left hacc]

lemma step_eq_none (hv : v ∉ s.S) (hacc : ¬ s.Accepts hv) : s.step v = none := by
  rw [step, dite_eq_left hv, dite_eq_right hacc]

variable (G) in
/-- The initial state: the one-vertex layout. -/
def init (v : V) : LEnc G k where
  S := {v}
  H := {{v}}
  left := id
  hH := isHier_singleton v
  hl := fun L hL hc => by
    rw [mem_singleton.1 hL, card_singleton] at hc
    omega
  hw := by
    rw [widthOn, sup_singleton]
    exact (outComplOn_self _).trans (Nat.one_le_iff_ne_zero.2 (NeZero.ne k))
  E :=
    { lab := fun _ _ => ⟨0, NeZero.pos k⟩
      φ := fun _ _ => id
      M := fun _ _ _ => false
      cons := fun L hL hc => by
        rw [mem_singleton.1 hL, card_singleton] at hc
        omega
      edges := fun L hL hc => by
        rw [mem_singleton.1 hL, card_singleton] at hc
        omega }

/-- The combinations enumerated by the dynamic programming at the step inserting `v`, over all
nodes of the input layout. -/
noncomputable def stepWork (v : V) : ℕ :=
  if hv : v ∉ s.S then
    ∑ t ∈ inputH s.H s.S v, Config.work (b := k) (inputH s.H s.S v) (inLeft s.S v s.left)
      (pBound k (2 * k)) (inEnc s.hH s.hl hv s.E) t
  else 0

end LEnc

variable {k : ℕ} [NeZero k]

/-- The procedure from the state `s`, inserting the vertices of `rest` in order. -/
noncomputable def runFromL : LEnc G k → List V → Option (LEnc G k)
  | s, [] => some s
  | s, v :: rest =>
    match s.step v with
    | some s' => runFromL s' rest
    | none => none

variable (G) in
/-- **The algorithm of Theorem 1.2 as in the paper**: insert the vertices in the order `vs`,
starting from the one-vertex layout, with the input encodings `inEnc` and the layouts returned by
the search. -/
noncomputable def runL (k : ℕ) [NeZero k] : List V → Option (LEnc G k)
  | [] => none
  | v :: rest => runFromL (LEnc.init G v) rest

theorem runFromL_spec : ∀ (rest : List V) (s : LEnc G k), rest.Nodup → (∀ x ∈ rest, x ∉ s.S) →
    ((runFromL s rest).isSome ↔ moduleWidth (indG G (s.S ∪ rest.toFinset)) ≤ k) ∧
      ∀ s', runFromL s rest = some s' → s'.S = s.S ∪ rest.toFinset
  | [], s, _, _ => by
    have hS : s.S ∪ ([] : List V).toFinset = s.S := by simp
    refine ⟨?_, fun s' e => ?_⟩
    · simp only [runFromL, Option.isSome_some, true_iff]
      exact (mw_congr_set hS).2 ((mwOn_le_iff s.hH.S_nonempty).2 ⟨s.H, s.hH, s.hw⟩)
    · simp only [runFromL, Option.some.injEq] at e
      rw [hS, ← e]
  | v :: rest, s, hnd, hdisj => by
    have hv : v ∉ s.S := hdisj v List.mem_cons_self
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    have hS' : s.S ∪ (v :: rest).toFinset = (s.S ∪ {v}) ∪ rest.toFinset := by
      ext x
      simp only [mem_union, List.mem_toFinset, List.mem_cons, mem_singleton]
      tauto
    by_cases hacc : s.Accepts hv
    · have ih := runFromL_spec rest (s.next hv hacc) hnd' (fun x hx hx' => by
        rw [LEnc.next_S] at hx'
        rcases mem_union.1 hx' with h | h
        · exact hdisj x (List.mem_cons_of_mem v hx) h
        · exact hvr (mem_singleton.1 h ▸ hx))
      simp only [runFromL, s.step_eq_some hv hacc]
      rw [mw_congr_set hS', hS']
      exact ih
    · simp only [runFromL, s.step_eq_none hv hacc, Option.isSome_none, Bool.false_eq_true,
        false_iff, reduceCtorEq, false_implies, implies_true, and_true]
      intro h
      rw [mw_congr_set hS'] at h
      exact hacc ((s.accepts_iff hv).2
        (mwOn_mono subset_union_left (s.hH.S_nonempty.mono subset_union_left) h))

/-- **Theorem 1.2 (correctness), for the procedure of the paper.**  For any ordering `vs` of the
vertices, the procedure succeeds if and only if `mw(G) ≤ k`, and then it returns a layout of `G`
of width at most `k`, with a class encoding of `G` on it with `k` labels (`LEnc.E`). -/
theorem runL_spec [Nonempty V] {vs : List V} (hnd : vs.Nodup) (hall : ∀ x, x ∈ vs) :
    ((runL G k vs).isSome ↔ moduleWidth G ≤ k) ∧
      ∀ s, runL G k vs = some s →
        s.S = univ ∧ ∃ U : Layout V, U.clusters = s.H ∧ U.width G ≤ k := by
  cases vs with
  | nil => exact absurd (hall (Classical.arbitrary V)) List.not_mem_nil
  | cons v rest =>
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    have hdisj : ∀ x ∈ rest, x ∉ (LEnc.init G (k := k) v).S := by
      intro x hx hxv
      rw [mem_singleton.1 hxv] at hx
      exact hvr hx
    have key := runFromL_spec rest (LEnc.init G (k := k) v) hnd' hdisj
    have huniv : ({v} : Finset V) ∪ rest.toFinset = univ := by
      ext x
      simp only [mem_union, mem_singleton, List.mem_toFinset, mem_univ, iff_true]
      rcases List.mem_cons.1 (hall x) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hS0 : (LEnc.init G (k := k) v).S = {v} := rfl
    rw [hS0, huniv, mwOn_univ_le_iff] at key
    refine ⟨key.1, fun s hs => ?_⟩
    have hS : s.S = univ := key.2 s hs
    refine ⟨hS, ⟨s.H, hS ▸ s.hH⟩, rfl, ?_⟩
    have hw := s.hw
    rw [hS] at hw
    simpa only [widthOn, Layout.width, outComplOn_univ_eq] using hw

/-- **Theorem 1.1 (correctness), for the procedure of the paper.**  If the procedure fails, then
`cw(G) > k`; otherwise its layout gives a clique-expression of `G` with at most `2k` labels and
at most `(2n - 1)(k² + 7k + 1)` operations (Proposition 2.1). -/
theorem runL_cliqueWidth [Nonempty V] {vs : List V} (hnd : vs.Nodup) (hall : ∀ x, x ∈ vs) :
    (runL G k vs = none → k < cliqueWidth G) ∧
      ∀ s, runL G k vs = some s → ∃ e : CExpr V, e.Bounded (2 * k) ∧ e.Defines G ∧
        e.size ≤ (2 * Fintype.card V - 1) * (k * k + 7 * k + 1) := by
  obtain ⟨h1, h2⟩ := runL_spec (G := G) (k := k) hnd hall
  refine ⟨fun hnone => ?_, fun s hs => ?_⟩
  · have hmw : ¬ moduleWidth G ≤ k := fun h => by
      have := h1.2 h
      rw [hnone] at this
      exact absurd this (by simp)
    exact lt_of_lt_of_le (not_le.1 hmw) (moduleWidth_le_cliqueWidth_le (G := G)).1
  · obtain ⟨-, U, -, hU⟩ := h2 s hs
    exact expr_of_layout_size (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)) U hU

/-! ### The work of the procedure -/

theorem step_work_le {S : Finset V} {H : Finset (Finset V)} {v : V} (hH : IsHier S H)
    (hv : v ∉ S) {l : Finset {x // x ∈ S ∪ {v}} → Finset {x // x ∈ S ∪ {v}}}
    (hl : OrderedChildren (inputH H S v) l)
    (ET : ClassEnc (indG G (S ∪ {v})) (inputH H S v) l (2 * k)) :
    ∑ t ∈ inputH H S v, Config.work (b := k) (inputH H S v) l (pBound k (2 * k)) ET t ≤
      (2 * S.card + 1) * 2 ^ (34000000000000 * k ^ 10) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hexp : 30000 * ((pBound k (2 * k) + 1) * (2 * k + k + 1)) ^ 2 ≤
      34000000000000 * k ^ 10 := by
    calc 30000 * ((pBound k (2 * k) + 1) * (2 * k + k + 1)) ^ 2
        ≤ 30000 * (33532 * k ^ 5) ^ 2 :=
          Nat.mul_le_mul_left 30000 (Nat.pow_le_pow_left (xi_le hk) 2)
      _ = 33731850720000 * k ^ 10 := by ring
      _ ≤ 34000000000000 * k ^ 10 := by gcongr; norm_num
  calc ∑ t ∈ inputH H S v, Config.work (b := k) (inputH H S v) l (pBound k (2 * k)) ET t
      ≤ ∑ _t ∈ inputH H S v, 2 ^ (34000000000000 * k ^ 10) :=
        sum_le_sum fun t ht => (Config.work_le (inputH_isHier hH hv) hl ET ht).trans
          (Nat.pow_le_pow_right (by norm_num) hexp)
    _ = (inputH H S v).card * 2 ^ (34000000000000 * k ^ 10) := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 * S.card + 1) * 2 ^ (34000000000000 * k ^ 10) :=
        Nat.mul_le_mul_right _ (card_inputH_le hH hv)

/-- The combinations enumerated by the dynamic programming of the procedure from `s` inserting
the vertices of `rest`: the same recursion as `runFromL`. -/
noncomputable def runFromWorkL : LEnc G k → List V → ℕ
  | _, [] => 0
  | s, v :: rest => s.stepWork v +
    match s.step v with
    | some s' => runFromWorkL s' rest
    | none => 0

variable (G) in
/-- The combinations enumerated by the dynamic programming of `runL`. -/
noncomputable def runWorkL (k : ℕ) [NeZero k] : List V → ℕ
  | [] => 0
  | v :: rest => runFromWorkL (LEnc.init G (k := k) v) rest

theorem runFromWorkL_le : ∀ (rest : List V) (s : LEnc G k), rest.Nodup → (∀ x ∈ rest, x ∉ s.S) →
    runFromWorkL s rest ≤
      ((s.S.card + rest.length) ^ 2 - s.S.card ^ 2) * 2 ^ (34000000000000 * k ^ 10)
  | [], s, _, _ => by simp [runFromWorkL]
  | v :: rest, s, hnd, hdisj => by
    have hv : v ∉ s.S := hdisj v List.mem_cons_self
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    set B := 2 ^ (34000000000000 * k ^ 10) with hB
    have hstep : s.stepWork v ≤ (2 * s.S.card + 1) * B := by
      rw [LEnc.stepWork, dite_eq_left hv]
      exact step_work_le s.hH hv (inLeft_spec s.hH s.hl hv) _
    have hcard : (s.S ∪ {v}).card = s.S.card + 1 := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hv), card_singleton]
    have harith : 2 * s.S.card + 1 + ((s.S.card + 1 + rest.length) ^ 2 - (s.S.card + 1) ^ 2) =
        (s.S.card + (v :: rest).length) ^ 2 - s.S.card ^ 2 := by
      obtain ⟨X, hX⟩ : ∃ X, X = (s.S.card + 1 + rest.length) ^ 2 := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = s.S.card ^ 2 := ⟨_, rfl⟩
      have e1 : (s.S.card + 1) ^ 2 = Y + 2 * s.S.card + 1 := by rw [hY]; ring
      have e2 : (s.S.card + (v :: rest).length) ^ 2 = X := by
        rw [hX, List.length_cons]; ring
      have e3 : Y + 2 * s.S.card + 1 ≤ X := by
        rw [← e1, hX]
        exact Nat.pow_le_pow_left (by omega) 2
      rw [e1, e2, ← hX, ← hY]
      omega
    have hmono : (2 * s.S.card + 1) * B ≤
        ((s.S.card + (v :: rest).length) ^ 2 - s.S.card ^ 2) * B := by
      rw [← harith]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    by_cases hacc : s.Accepts hv
    · have ih := runFromWorkL_le rest (s.next hv hacc) hnd' (fun x hx hx' => by
        rw [LEnc.next_S] at hx'
        rcases mem_union.1 hx' with h | h
        · exact hdisj x (List.mem_cons_of_mem v hx) h
        · exact hvr (mem_singleton.1 h ▸ hx))
      rw [LEnc.next_S, hcard] at ih
      simp only [runFromWorkL, s.step_eq_some hv hacc]
      calc s.stepWork v + runFromWorkL (s.next hv hacc) rest
          ≤ (2 * s.S.card + 1) * B + ((s.S.card + 1 + rest.length) ^ 2 - (s.S.card + 1) ^ 2) * B :=
            Nat.add_le_add hstep ih
        _ = ((s.S.card + (v :: rest).length) ^ 2 - s.S.card ^ 2) * B := by
            rw [← add_mul, harith]
    · simp only [runFromWorkL, s.step_eq_none hv hacc, add_zero]
      exact hstep.trans hmono

/-- **The work of Theorem 1.2, for the procedure of the paper.**  For any ordering of the `n`
vertices, the dynamic programming of `runL` enumerates at most `n² 2^{34·10¹² k¹⁰}` combinations
over all steps. -/
theorem runWorkL_le [Nonempty V] {vs : List V} (hnd : vs.Nodup) (hall : ∀ x, x ∈ vs) :
    runWorkL G k vs ≤ Fintype.card V ^ 2 * 2 ^ (34000000000000 * k ^ 10) := by
  have hlen : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
    congr 1
    ext x
    simp [hall x]
  cases vs with
  | nil => exact absurd (hall (Classical.arbitrary V)) List.not_mem_nil
  | cons v rest =>
    obtain ⟨hvr, hnd'⟩ := List.nodup_cons.1 hnd
    have hdisj : ∀ x ∈ rest, x ∉ (LEnc.init G (k := k) v).S := by
      intro x hx hxv
      rw [mem_singleton.1 hxv] at hx
      exact hvr hx
    have key := runFromWorkL_le rest (LEnc.init G (k := k) v) hnd' hdisj
    have hS0 : (LEnc.init G (k := k) v).S = {v} := rfl
    rw [hS0, card_singleton] at key
    rw [List.length_cons] at hlen
    show runFromWorkL (LEnc.init G (k := k) v) rest ≤ _
    refine key.trans (Nat.mul_le_mul_right _ ?_)
    rw [← hlen, add_comm rest.length 1]
    exact Nat.sub_le _ _

end Run

end CwApprox
