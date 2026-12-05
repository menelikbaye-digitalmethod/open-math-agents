import Mathlib

/-!
# An optimal gradient vector field on the matching complex M₇

Source: Anupam Mondal, Sajal Mukherjee, Kuldeep Saha, *Topology of matching complexes of
complete graphs via discrete Morse theory*, https://arxiv.org/abs/2305.02973 (v5,
16 Oct 2024; Discrete Mathematics & Theoretical Computer Science 26:3, 2024).

Abstract: "We also augment this near-optimal gradient vector field to one that we
conjecture to be optimal." Section 5:
"Conjecture 5.1. A gradient vector field on M₇ with respect to which there are 22 critical
2-simplices, two critical 1-simplices, and one critical 0-simplex, is an optimal one."

Formalization notes (all definitions follow Sections 2.1 and 2.3 of the paper).
* M₇ is the matching complex of K₇: its vertices are the edges of K₇, i.e. the 2-element
  subsets of `Fin 7`, and its simplices are the sets of pairwise disjoint edges
  (`IsSimplex`). The empty simplex is allowed, as in the paper, where a pair (∅, α) with
  a 0-simplex α may occur in a discrete vector field. A d-simplex has d + 1 vertices.
* Definition 2.2: a discrete vector field is a set of pairs (α, β) of simplices with
  α ⊊ β and dim β = dim α + 1, each simplex lying in at most one pair. Since M₇ is finite,
  it is a `Finset` of pairs.
* V-path: α₀, β₀, α₁, β₁, …, α_k, β_k, α_{k+1} of d- and (d+1)-simplices with (αᵢ, βᵢ) ∈ V
  and βᵢ ⊋ α_{i+1} ≠ αᵢ; it is a nontrivial closed path if k ≥ 0 and α_{k+1} = α₀.
  Definition 2.3: a gradient vector field is a discrete vector field with no nontrivial
  closed V-path.
* Critical simplex: a nonempty simplex α that lies in no pair of V, or a 0-simplex α
  with (∅, α) ∈ V.
* Section 2.3: a gradient vector field is optimal if its number of critical simplices is
  the least possible among all gradient vector fields on the same complex.
-/

namespace OMA.S_arxiv_2305_02973

/-- A finite set of vertices of M₇ (edges of K₇ are 2-subsets of `Fin 7`). -/
abbrev Simplex := Finset (Finset (Fin 7))

/-- σ is a simplex of M₇: a set of pairwise disjoint edges of K₇ (a matching). -/
def IsSimplex (σ : Simplex) : Prop :=
  (∀ e ∈ σ, e.card = 2) ∧ (σ : Set (Finset (Fin 7))).PairwiseDisjoint id

/-- Definition 2.2: a discrete vector field on M₇. -/
def IsDiscreteVectorField (V : Finset (Simplex × Simplex)) : Prop :=
  (∀ p ∈ V, IsSimplex p.1 ∧ IsSimplex p.2 ∧ p.1 ⊂ p.2 ∧ p.2.card = p.1.card + 1) ∧
  ∀ σ : Simplex, (V.filter (fun p => p.1 = σ ∨ p.2 = σ)).card ≤ 1

/-- V admits a nontrivial closed V-path α₀, β₀, …, α_k, β_k, α_{k+1} = α₀. -/
def HasClosedPath (V : Finset (Simplex × Simplex)) : Prop :=
  ∃ (k : ℕ) (α β : ℕ → Simplex),
    (∀ i ≤ k, (α i, β i) ∈ V ∧ α (i + 1) ⊆ β i ∧ (α (i + 1)).card = (α i).card ∧
      α (i + 1) ≠ α i) ∧ α (k + 1) = α 0

/-- Definition 2.3: a gradient vector field on M₇. -/
def IsGradient (V : Finset (Simplex × Simplex)) : Prop :=
  IsDiscreteVectorField V ∧ ¬ HasClosedPath V

/-- α is critical with respect to V. -/
def IsCritical (V : Finset (Simplex × Simplex)) (α : Simplex) : Prop :=
  α.Nonempty ∧ ((∀ p ∈ V, p.1 ≠ α ∧ p.2 ≠ α) ∨ (α.card = 1 ∧ (∅, α) ∈ V))

/-- The number of critical d-simplices of M₇ with respect to V. -/
noncomputable def numCritDim (V : Finset (Simplex × Simplex)) (d : ℕ) : ℕ :=
  Set.ncard {σ : Simplex | IsSimplex σ ∧ σ.card = d + 1 ∧ IsCritical V σ}

/-- The number of critical simplices of M₇ with respect to V. -/
noncomputable def numCrit (V : Finset (Simplex × Simplex)) : ℕ :=
  Set.ncard {σ : Simplex | IsSimplex σ ∧ IsCritical V σ}

/-- V is optimal: no gradient vector field on M₇ has fewer critical simplices. -/
def IsOptimal (V : Finset (Simplex × Simplex)) : Prop :=
  IsGradient V ∧ ∀ W, IsGradient W → numCrit V ≤ numCrit W

/-- Conjecture 5.1. -/
theorem main : ∀ V : Finset (Simplex × Simplex), IsGradient V →
    numCritDim V 2 = 22 → numCritDim V 1 = 2 → numCritDim V 0 = 1 → IsOptimal V := by
  sorry

end OMA.S_arxiv_2305_02973
