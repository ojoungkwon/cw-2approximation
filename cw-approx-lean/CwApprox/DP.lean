import CwApprox.DPClean

/-!
# The dynamic programming of Proposition 6.3 (Claim 6.7 and the bottom-up search)

A state at `t` (`St`) records the local choice at `t`, the partition `𝒫_t` of the positions at
`t` by connectivity in `H_t` (as a relation; inactive positions are singletons), the number of
components of `H_t` without positions at `t` and the number of roots in `H_t` (both capped at
two), and for each comparison graph the relations `Reach_{t,0}` and `Reach_{t,1}` on `B_t`.

`stateOf t χ` is the state of the choices `χ` in the subtree of `t`; `merge t c σs` computes the
state at `t` from a local choice `c` at `t` and the states `σs` of the children, using only these
data (through the auxiliary graphs `L` of Claim 6.7); `MergeOK` is the test for rejecting the
combination.  `Real t` is the set of realizable states and `Step t R` the states obtained from
local choices and states in `R` at the children.
-/

open Finset Relation

namespace CwApprox

namespace Config

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {b : ℕ} [NeZero b]
  {HT : Finset (Finset V)} {leftT : Finset V → Finset V} {G : SimpleGraph V}
  [DecidableRel G.Adj] {w p : ℕ}

/-- The nodes of the subtree of `t`. -/
def subT (HT : Finset (Finset V)) (t : Finset V) : Set (Finset V) := {r | r ∈ HT ∧ r ⊆ t}

/-- The node `t` and its children. -/
def nodeKids (leftT : Finset V → Finset V) (t : Finset V) : Set (Finset V) :=
  {r | r = t ∨ (1 < t.card ∧ (r = kid leftT t true ∨ r = kid leftT t false))}

/-- The states of the dynamic programming. -/
structure St (V : Type*) (w b : ℕ) where
  loc : Config V b
  part : Pos V → Pos V → Prop
  comps : ℕ
  roots : ℕ
  reach : Bool → CV V w b → CV V w b → ℕ → Prop

open Classical in
/-- The active positions. -/
noncomputable def actF (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) : Finset (Pos V) :=
  (Pos.all HT p).filter χ.act

open Classical in
/-- The roots. -/
noncomputable def rootsF (HT : Finset (Finset V)) (p : ℕ) (χ : Config V b) : Finset (Pos V) :=
  (Pos.all HT p).filter χ.IsRoot

/-- The state at `t` of the choices `χ` in the subtree of `t`. -/
noncomputable def stateOf (HT : Finset (Finset V)) (p : ℕ) (ET : ClassEnc G HT leftT w)
    (t : Finset V) (χ : Config V b) : St V w b where
  loc := sel HT {t} fun _ => χ
  part z z' := z.host HT = t ∧ z'.host HT = t ∧
    MGraph.walk ((hG (sel HT (subT HT t) fun _ => χ)).restrict (Jt HT (Pos.host HT) t))
      (z, 0) (z', 0)
  comps := min 2 (MGraph.compsOf (hG (sel HT (subT HT t) fun _ => χ))
    (actF HT p (sel HT (subT HT t) fun _ => χ)) (Jt HT (Pos.host HT) t) (Bt (Pos.host HT) t))
  roots := min 2 (rootsF HT p (sel HT (subT HT t) fun _ => χ)).card
  reach e u v j := u ∈ Bt (carC HT) t ∧ v ∈ Bt (carC HT) t ∧
    MGraph.walk (MGraph.restrict (cmpGraph ET (sel HT (subT HT t) fun _ => χ) e) (Jt HT (carC HT) t))
      (u, 0) (v, j)

/-- The local choices at `t` and at its children, glued. -/
noncomputable def glue (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (t : Finset V)
    (c : Config V b) (σs : Bool → St V w b) : Config V b :=
  sel HT (nodeKids leftT t) fun r =>
    if r = t then c else if r = kid leftT t true then (σs true).loc else (σs false).loc

/-- The auxiliary graph `L` for the partition `𝒫_t`. -/
noncomputable def mergeH (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (t : Finset V)
    (c : Config V b) (σs : Bool → St V w b) : MGraph (Pos V) :=
  MGraph.auxL (fun cc z z' j => 1 < t.card ∧ j = 0 ∧ (σs cc).part z z')
    (MGraph.locArcs (hG (glue HT leftT t c σs)) (Jt HT (Pos.host HT) t) (Bt (Pos.host HT) t))

/-- The auxiliary graph `L` for a comparison graph. -/
noncomputable def mergeQ (HT : Finset (Finset V)) (leftT : Finset V → Finset V)
    (ET : ClassEnc G HT leftT w) (t : Finset V) (c : Config V b) (σs : Bool → St V w b)
    (e : Bool) : MGraph (CV V w b) :=
  MGraph.auxL (fun cc u v j => 1 < t.card ∧ (σs cc).reach e u v j)
    (MGraph.locArcs (cmpGraph ET (glue HT leftT t c σs) e) (Jt HT (carC HT) t) (Bt (carC HT) t))

open Classical in
/-- The merged parts of `Z` without positions at `t`. -/
noncomputable def mergeZ (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (t : Finset V) (c : Config V b) (σs : Bool → St V w b) : ℕ :=
  ((((actF HT p (glue HT leftT t c σs)).filter
      (· ∈ MGraph.bset (Bt (Pos.host HT) t) (Bk leftT (Pos.host HT) t))).image fun z =>
    ((actF HT p (glue HT leftT t c σs)).filter
      (· ∈ MGraph.bset (Bt (Pos.host HT) t) (Bk leftT (Pos.host HT) t))).filter fun z' =>
        MGraph.walk (mergeH HT leftT t c σs) (z, 0) (z', 0)).filter
    fun C => ∀ y ∈ C, y ∉ Bt (Pos.host HT) t).card

/-- **The merge of Claim 6.7.** -/
noncomputable def merge (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (ET : ClassEnc G HT leftT w) (t : Finset V) (c : Config V b) (σs : Bool → St V w b) :
    St V w b where
  loc := c
  part z z' := z.host HT = t ∧ z'.host HT = t ∧ MGraph.walk (mergeH HT leftT t c σs) (z, 0) (z', 0)
  comps := min 2 ((if 1 < t.card then (σs true).comps + (σs false).comps else 0) +
    mergeZ HT leftT p t c σs)
  roots := min 2 ((if 1 < t.card then (σs true).roots + (σs false).roots else 0) +
    (rootsF HT p c).card)
  reach e u v j := u ∈ Bt (carC HT) t ∧ v ∈ Bt (carC HT) t ∧
    MGraph.walk (mergeQ HT leftT ET t c σs e) (u, 0) (v, j)

/-- The combination is not rejected: consistency with the children and no closed walk with
exactly one marked arc. -/
def MergeOK (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (ET : ClassEnc G HT leftT w)
    (t : Finset V) (c : Config V b) (σs : Bool → St V w b) : Prop :=
  (1 < t.card → ∀ cc, (glue HT leftT t c σs).ConsEdge (kid leftT t cc)) ∧
  ∀ e, ¬ ∃ u ∈ MGraph.bset (Bt (carC HT) t) (Bk leftT (carC HT) t),
    MGraph.walk (mergeQ HT leftT ET t c σs e) (u, 0) (u, 1)

/-- Clean choices in the subtree of `t` satisfying all conditions there. -/
structure SubOK (HT : Finset (Finset V)) (p : ℕ) (ET : ClassEnc G HT leftT w) (t : Finset V)
    (χ : Config V b) : Prop where
  loc : ∀ r ∈ HT, r ⊆ t → (sel HT (subT HT t) fun _ => χ).LocOK HT p r
  cons : ∀ s ∈ HT, s ⊂ t → (sel HT (subT HT t) fun _ => χ).ConsEdge s
  good : ∀ e, ¬ ∃ u ∈ Jt HT (carC HT) t,
    MGraph.walk (MGraph.restrict (cmpGraph ET (sel HT (subT HT t) fun _ => χ) e) (Jt HT (carC HT) t))
      (u, 0) (u, 1)
  clean : (sel HT (subT HT t) fun _ => χ).Clean HT p

/-- The realizable states at `t`. -/
def Real (HT : Finset (Finset V)) (p : ℕ) (ET : ClassEnc G HT leftT w) (t : Finset V) :
    Set (St V w b) :=
  {σ | ∃ χ, SubOK HT p ET t χ ∧ σ = stateOf HT p ET t χ}

/-- One step of the dynamic programming: all states obtained from a clean local choice at `t`
and states at the children taken from `R`. -/
def Step (HT : Finset (Finset V)) (leftT : Finset V → Finset V) (p : ℕ)
    (ET : ClassEnc G HT leftT w) (t : Finset V) (R : Bool → Set (St V w b)) : Set (St V w b) :=
  {σ | ∃ c σs, c = sel HT {t} (fun _ => c) ∧ c.Clean HT p ∧ c.LocOK HT p t ∧
    (1 < t.card → ∀ cc, σs cc ∈ R cc) ∧ MergeOK HT leftT ET t c σs ∧
    σ = merge HT leftT p ET t c σs}

/-- The acceptance test at the root: one root and one component. -/
def Accept (σ : St V w b) : Prop :=
  σ.roots = 1 ∧ ((σ.comps = 0 ∧ ∃ z, σ.loc.act z ∧ ∀ z', σ.loc.act z' → σ.part z z') ∨
    (σ.comps = 1 ∧ ∀ z, ¬ σ.loc.act z))

end Config

end CwApprox
