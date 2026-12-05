import Mathlib
/-! # Fourier dimension of radial set
Source: https://mathoverflow.net/questions/355999 -/
namespace OMA.S_mo_355999
open MeasureTheory
/-- Fourier dimension in ambient dimension `d`: the supremum of the exponents in `[0,d]` for which a probability measure carried by `A` has Fourier decay of order `s/2`. Inserting zero gives dimension zero if there are no such exponents. -/
noncomputable def fdim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (d : ℕ) (A : Set E) : ℝ :=
  sSup (insert 0 {s : ℝ | s ∈ Set.Icc 0 (d : ℝ) ∧ ∃ μ : Measure E, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ A) ∧ ∃ C : ℝ, ∀ ξ : E, (1 + ‖ξ‖) ^ (s / 2) * ‖∫ x, Complex.exp (↑(-2 * Real.pi * (@inner ℝ E _ x ξ)) * Complex.I) ∂μ‖ ≤ C})
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 →
  fdim n {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ A} = (n : ℝ) - 1 + fdim 1 A := by sorry
end OMA.S_mo_355999
