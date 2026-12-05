import Mathlib

/-!
# Representation theory applied to abstract harmonic analysis

Source: https://mathoverflow.net/questions/485612
Credit: @Andyi955

Let `G` be a compact Hausdorff topological group, and let `(π₁, H₁)` and `(π₂, H₂)` be two
strongly continuous irreducible unitary representations of `G` on complex Hilbert spaces `H₁`
and `H₂` that are not unitarily equivalent. The question asks whether there must exist an
element `g ∈ G` such that the operator spectra `spectrum ℂ (π₁ g)` and `spectrum ℂ (π₂ g)` are
disjoint.

Conventions:
- A unitary representation of `G` on a complex Hilbert space `H` is a group homomorphism
  `G →* unitary (H →L[ℂ] H)` that is strongly continuous (`g ↦ π g v` is continuous for every
  `v : H`).
- Irreducibility is topological irreducibility: `H` is nontrivial and the only closed
  `G`-invariant subspaces of `H` are `⊥` and `⊤`.
- Unitary equivalence is the existence of a surjective linear isometry `U : H₁ ≃ₗᵢ[ℂ] H₂`
  intertwining `π₁` and `π₂`.
-/

namespace OMA.S_mo_485612

/-- A strongly continuous unitary representation of a topological group `G` on a complex Hilbert
space `H`. -/
structure UnitaryRep (G H : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The group homomorphism into the unitary group of bounded linear operators on `H`. -/
  toFun : G →* unitary (H →L[ℂ] H)
  /-- Strong continuity: each orbit map `g ↦ π(g) v` is continuous. -/
  stronglyContinuous : ∀ v : H, Continuous (fun g : G => (toFun g : H →L[ℂ] H) v)

/-- The bounded linear operator associated to `g : G` by a unitary representation `π`. -/
noncomputable def UnitaryRep.op {G H : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : UnitaryRep G H) (g : G) : H →L[ℂ] H :=
  (π.toFun g : H →L[ℂ] H)

/-- A unitary representation is irreducible if its Hilbert space is nontrivial and its only closed
`G`-invariant complex linear subspaces are `⊥` and `⊤`. -/
def IsIrreducible {G H : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : UnitaryRep G H) : Prop :=
  Nontrivial H ∧
    ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (∀ g : G, ∀ v ∈ W, π.op g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Two unitary representations of `G` are unitarily equivalent if there is a surjective complex
linear isometry between their Hilbert spaces intertwining the actions of `G`. -/
def UnitarilyEquiv {G H₁ H₂ : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : UnitaryRep G H₁) (π₂ : UnitaryRep G H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (v : H₁), U (π₁.op g v) = π₂.op g (U v)

/-- For every compact Hausdorff topological group `G` and any two unitarily inequivalent
strongly continuous irreducible unitary representations `π₁, π₂` of `G` on complex Hilbert spaces,
there exists `g : G` such that `spectrum ℂ (π₁.op g)` and `spectrum ℂ (π₂.op g)` are disjoint. -/
theorem main :
    ∀ (G H₁ H₂ : Type)
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (π₁ : UnitaryRep G H₁) (π₂ : UnitaryRep G H₂),
      IsIrreducible π₁ →
      IsIrreducible π₂ →
      ¬ UnitarilyEquiv π₁ π₂ →
      ∃ g : G, Disjoint (spectrum ℂ (π₁.op g)) (spectrum ℂ (π₂.op g)) := by
  sorry

end OMA.S_mo_485612
