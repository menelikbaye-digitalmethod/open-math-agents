import Mathlib

/-!
# Can a spherical simplicial complex have more than one central inversion?

Source: https://mathoverflow.net/questions/387494

Setting of the question (paraphrased): Δ is a finite connected simplicial complex. A simplicial
map φ : Δ → Δ is an inversion when φ is an involution (φ ∘ φ = id) and φ fixes, as a set, no
face of Δ except the empty face and (possibly) Δ itself. The question asks three things; only the
first one is stated here: when Δ has more than one inversion, must any two of them commute?
`main` is the universal claim that any two inversions of a finite connected simplicial complex
commute.

Formalisation notes.
* A finite abstract simplicial complex on a finite vertex type `V` is a finite family of
  nonempty finite subsets of `V` (its faces), closed under taking nonempty subsets, in which every
  vertex `v` occurs as the face `{v}`. The empty face is left implicit; it is fixed by every map
  and is excepted in the question.
* The complex is connected when its 1-skeleton, the simple graph on `V` whose edges are the
  two-element faces, is connected (`SimpleGraph.Connected`; in particular `V` is nonempty).
* A simplicial self-map is a vertex map `f : V → V` sending every face `s` to a face `s.image f`.
* `f` fixes the face `s` set-wise when `s.image f = s`. The face Δ itself exists only when the
  whole vertex set is a face (Δ is then a full simplex), so the exception for Δ is the face
  `Finset.univ`, which is excepted only in that case.
* Two inversions commute when `φ ∘ ψ = ψ ∘ φ`. Two equal inversions commute trivially, so asking
  this for every pair of inversions is the same as asking it when there is more than one.
-/

namespace OMA.S_mo_387494

/-- A finite abstract simplicial complex on the finite vertex type `V`: its faces are nonempty,
closed under nonempty subsets, and every vertex is a face. -/
structure SComplex (V : Type) [Fintype V] [DecidableEq V] where
  /-- The nonempty faces. -/
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ faces
  singleton_mem : ∀ v : V, {v} ∈ faces

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The 1-skeleton: distinct vertices `u`, `v` are adjacent when `{u, v}` is a face. -/
def SComplex.skeleton (K : SComplex V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ({u, v} : Finset V) ∈ K.faces

/-- The complex is connected: its 1-skeleton is a connected graph. -/
def SComplex.Connected (K : SComplex V) : Prop :=
  K.skeleton.Connected

/-- A simplicial self-map: every face is sent to a face. -/
def SComplex.IsSimplicial (K : SComplex V) (f : V → V) : Prop :=
  ∀ s ∈ K.faces, s.image f ∈ K.faces

/-- An inversion: a simplicial involution fixing set-wise no nonempty face other than the whole
vertex set (which is a face only when the complex is a full simplex). -/
def SComplex.IsInversion (K : SComplex V) (f : V → V) : Prop :=
  K.IsSimplicial f ∧ (∀ v, f (f v) = v) ∧
    ∀ s ∈ K.faces, s ≠ Finset.univ → s.image f ≠ s

/-- Any two inversions of a finite connected simplicial complex commute. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SComplex V), K.Connected →
      ∀ φ ψ : V → V, K.IsInversion φ → K.IsInversion ψ → φ ∘ ψ = ψ ∘ φ := by
  sorry

end OMA.S_mo_387494
