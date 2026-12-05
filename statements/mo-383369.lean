import Mathlib

/-!
# Existence for the Dirichlet Galerkin equation
https://mathoverflow.net/questions/383369

Use the Dirichlet eigenfunction coordinates of the Galerkin space. The stiffness
form is diagonal with positive eigenvalues. The vector b contains the coordinates
of the load against the eigenfunctions. The projected nonlinear term is integrated
against each eigenfunction, which suffices for all tests in their span. We use the
bounded measurable representatives mentioned in the question and permit any finite
measure in place of restricted volume.
-/

namespace OMA.S_mo_383369

open MeasureTheory

def expansion {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (c : Fin k → ℝ) (x : X) : ℝ :=
  ∑ i, c i * φ i x

theorem main :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (k : ℕ) (φ : Fin k → X → ℝ) (eigenvalue b : Fin k → ℝ) (ζ : ℝ → ℝ),
      (∀ i, Measurable (φ i)) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i x, ‖φ i x‖ ≤ B) →
      (∀ i, 0 < eigenvalue i) →
      Continuous ζ → (∀ t, 0 ≤ ζ t) → ζ 0 = 0 →
      Monotone (fun t => ζ t * t) → Differentiable ℝ (fun t => ζ t * t) →
      (∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, ∀ t ∈ K, ‖deriv (fun t => ζ t * t) t‖ ≤ C) →
      ∃ c : Fin k → ℝ, ∀ i,
        eigenvalue i * c i + (∫ x, ζ (expansion φ c x) * expansion φ c x * φ i x ∂μ) = b i := by
  sorry

end OMA.S_mo_383369
