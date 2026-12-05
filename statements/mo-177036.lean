import Mathlib

/-!
# Hausdorff limits of complex projective curves

Source: https://mathoverflow.net/questions/177036

Complex projective space is represented by rank-one orthogonal projections. This
embedding into a finite-dimensional matrix space supplies a compatible metric for
Hausdorff convergence and an ambient smooth structure for testing immersion. A
projective curve is represented by the homogeneous prime ideal of its affine cone,
of Krull dimension two. This includes singular curves, whose normalizations give
the compact Riemann surface parametrizations in the question.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_177036

open Filter
open scoped Manifold ContDiff Topology

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℂ
abbrev ProjectionMatrix (n : ℕ) := Fin (n + 1) × Fin (n + 1) → ℂ
abbrev Polynomial (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

/-- The orthogonal projection onto the line through a nonzero homogeneous vector. -/
noncomputable def projection {n : ℕ} (z : Coordinates n) : ProjectionMatrix n :=
  fun ij => (z ij.1 * star (z ij.2)) / (∑ i, Complex.normSq (z i) : ℝ)

/-- The projective zero locus of a family of homogeneous polynomials. -/
def zeroLocus {n : ℕ} (S : Set (Polynomial n)) : Set (ProjectionMatrix n) :=
  projection '' {z : Coordinates n | z ≠ 0 ∧ ∀ p ∈ S, MvPolynomial.eval z p = 0}

theorem main :
    ∀ (n d : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
      (e : M → ProjectionMatrix n),
      Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ProjectionMatrix n) ∞ e →
      Set.range e ⊆ projection '' {z : Coordinates n | z ≠ 0} →
      ∀ S : ℕ → Set (Polynomial n),
        (∀ k p, p ∈ S k → ∃ j : ℕ, p.IsHomogeneous j) →
        (∀ k, (Ideal.span (S k)).IsPrime ∧
          ringKrullDim ((Polynomial n) ⧸ Ideal.span (S k)) = 2) →
        Tendsto (fun k => Metric.hausdorffEDist (zeroLocus (S k)) (Set.range e)) atTop (𝓝 0) →
        ∃ P : Set (Polynomial n),
          (∀ p ∈ P, ∃ j : ℕ, p.IsHomogeneous j) ∧ Set.range e = zeroLocus P := by
  sorry

end OMA.S_mo_177036
