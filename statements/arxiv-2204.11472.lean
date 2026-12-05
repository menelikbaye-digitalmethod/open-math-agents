import Mathlib

namespace OMA.S_arxiv_2204_11472

open MeasureTheory
open scoped BigOperators ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def polyaBound {d : ℕ} (ρ : Space d → ℝ) (k : ℕ) : ℝ :=
  let unitBallVolume := (volume (Metric.ball (0 : Space d) 1)).toReal
  4 * Real.pi ^ 2 *
    Real.rpow ((k : ℝ) / (unitBallVolume * ∫ x, ρ x)) (2 / (d : ℝ))

noncomputable def mass {d : ℕ} (ρ u : Space d → ℝ) : ℝ :=
  ∫ x, ρ x * (u x)^2

noncomputable def energy {d : ℕ} (ρ u : Space d → ℝ) : ℝ :=
  ∫ x, ρ x * ‖fderiv ℝ u x‖^2

/-- The Pólya bound for densities asked by Bucur, Martinet and Oudet in
"Maximization of Neumann eigenvalues", https://arxiv.org/abs/2204.11472.
The min–max bound in equation (2) is stated through arbitrarily near-optimal
test spaces. Positive weighted mass for every nonzero coefficient vector
means the chosen functions are independent on the support of the density
in weighted L². -/
theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : Space d → ℝ),
    Integrable ρ → (∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1) → 0 < (∫ x, ρ x) →
    ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ f : Fin (k + 1) → Space d → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          let u := fun x => ∑ i, c i * f i x
          0 < mass ρ u ∧ energy ρ u ≤ (polyaBound ρ k + ε) * mass ρ u := by
  sorry

end OMA.S_arxiv_2204_11472
