import Mathlib

/-!
# Finiteness of limit cycles on affine surfaces

Source: https://mathoverflow.net/questions/500613 (Ali Taghavi, 2025-09-20; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Is it true to say that every polynomial vector field on a connected affine 2 dimensional manifold $M$ has finitely many limit cycle?” Here a polynomial vector field is a polynomial section of the tangent bundle in its induced affine charts.

Conventions: The surface is real, Hausdorff, second countable, connected, and without boundary, with a Mathlib charted space modeled on `EuclideanSpace ℝ (Fin 2)`. Each atlas transition agrees on its source with an invertible affine map of the model plane. A section is a dependent function into the tangent spaces. Near every point, the chart differential sends the section to two real bivariate polynomials evaluated at the base coordinates. A periodic orbit is the image of a nonconstant Mathlib manifold integral curve defined on all real times with a positive period. It is a limit cycle if it has an open neighborhood containing no other periodic orbit in its entirety. Finiteness counts these orbit images as sets of points.

Not stated here: The planar finiteness theorem, the analytic finiteness claim for compact surfaces, or the question about analytic compactification.
-/

namespace OMA.S_mo_500613

open scoped Manifold

universe u

/-- The real Euclidean model plane, with its two coordinates indexed by `Fin 2`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Every change of atlas coordinates is the restriction of an invertible affine map. -/
def HasAffineTransitions (M : Type u) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  ∀ e ∈ atlas Plane M, ∀ e' ∈ atlas Plane M,
    ∃ a : ContinuousAffineEquiv ℝ Plane Plane,
      Set.EqOn (e.symm.trans e') a (e.symm.trans e').source

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]

/-- In the tangent coordinates induced by a chart, the fiber components of the section
are locally real polynomials in the two base coordinates. -/
def IsPolynomialVectorField (X : (x : M) → TangentSpace 𝓘(ℝ, Plane) x) : Prop :=
  ∀ x : M, ∃ U : Set M,
    IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧
    ∃ p : Fin 2 → MvPolynomial (Fin 2) ℝ,
      ∀ y ∈ U, ∃ D : Plane →L[ℝ] Plane,
        HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (chartAt Plane x) y D ∧
        ∀ i : Fin 2, (D (X y)) i = MvPolynomial.eval ((chartAt Plane x) y) (p i)

/-- A periodic orbit is the image of a nonconstant integral curve with a positive period. -/
def IsPeriodicOrbit (X : (x : M) → TangentSpace 𝓘(ℝ, Plane) x) (C : Set M) : Prop :=
  ∃ γ : ℝ → M, ∃ T : ℝ,
    0 < T ∧ Function.Periodic γ T ∧ IsMIntegralCurve γ X ∧
    (∃ s t : ℝ, γ s ≠ γ t) ∧ Set.range γ = C

/-- A limit cycle is a periodic orbit isolated among periodic orbits. -/
def IsLimitCycle (X : (x : M) → TangentSpace 𝓘(ℝ, Plane) x) (C : Set M) : Prop :=
  IsPeriodicOrbit X C ∧
    ∃ U : Set M, IsOpen U ∧ C ⊆ U ∧
      ∀ C' : Set M, (IsPeriodicOrbit X C' → (C' ⊆ U → C' = C))

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace Plane M],
      (HasAffineTransitions M →
        ∀ X : (x : M) → TangentSpace 𝓘(ℝ, Plane) x,
          (IsPolynomialVectorField X → Set.Finite {C : Set M | IsLimitCycle X C})) := by
  sorry

end OMA.S_mo_500613
