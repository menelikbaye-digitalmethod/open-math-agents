import Mathlib

/-!
# Time scale matching the Gaussian entropy decay rates

Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon and Hossein Gorji,
*Fisher entropic Fokker-Planck model of monatomic rarefied gases*,
Section 4.5, equations (45)–(47).
https://arxiv.org/abs/2509.06610

In the normalization of unit density and unit temperature, the three positive
covariance eigenvalues sum to three. Away from the isotropic equilibrium,
the Boltzmann and Fisher entropic Fokker-Planck rates calculated in the paper
agree exactly when the model time scale is twice the viscosity over pressure.
-/

namespace OMA.S_arxiv_2509_06610

open scoped BigOperators

theorem main : ∀ (ev : Fin 3 → ℝ) (p μ τ : ℝ),
    (∀ i, 0 < ev i) → (∑ i, ev i) = 3 → (∃ i, ev i ≠ 1) →
    0 < p → 0 < μ → 0 < τ →
    (-(p / (2 * μ)) * (∑ i, (1 / ev i - 1)) =
      -(1 / τ) * (∑ i, (1 / ev i - 1) ^ 2 * ev i) ↔ τ = 2 * μ / p) := by
  sorry

end OMA.S_arxiv_2509_06610
