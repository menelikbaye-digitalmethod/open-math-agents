import Mathlib

/-!
# Biconfluent Heun reduction of the eigenfunction ODE

MathOverflow question 168872, https://mathoverflow.net/questions/168872,
and Michael Renardy’s answer, https://mathoverflow.net/a/169000. An exponential gauge and a
positive real rescaling put the ODE in the form of DLMF 31.12.3 with
vanishing coefficient of the inverse-linear term in the first derivative.
-/

namespace OMA.S_mo_168872

noncomputable def eigenOperator (α β κ σ lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv (deriv f) x + x * (β - 2 * α * x) * κ / σ * deriv f x -
    (2 * α * κ - lam ^ 2 * (β - 2 * α * x) ^ 2) / σ * f x

noncomputable def heunOperator (δ A q : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * deriv (deriv u) z - z * (δ + z) * deriv u z + (A * z - q) * u z

theorem main :
    ∀ (α β κ σ lam : ℝ), α < 0 → 0 < β → 0 < κ → 0 < σ →
      ∃ (s b c δ A q : ℝ), 0 < s ∧
        ∀ (u : ℝ → ℝ),
          (∀ z > 0, DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z) →
          ∀ x > 0,
            eigenOperator α β κ σ lam (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) x =
              Real.exp (c * x - b * x ^ 2) * s * heunOperator δ A q u (s * x) := by
  sorry

end OMA.S_mo_168872
