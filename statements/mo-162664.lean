import Mathlib

/-!
# Optimization problem involving multivariate normal

Source: https://mathoverflow.net/questions/162664
Credit: Sudharsan Rajendiran

The asker would like to prove (supported by simulations) that for every n ≥ 3 the function
h(μ₁, …, μₙ) = ∫_{-c}^{c} φ(t)/Φ(t) · ∑_{i=1}^{n} ∏_{j=1}^{n} Φ(t + μᵢ - μⱼ) dt
is minimized on the diagonal μ₁ = ⋯ = μₙ, where φ and Φ are the standard normal density and
distribution function.

Conventions: the question leaves the integration bound c unspecified; we take it to be an
arbitrary real c > 0. Since h is constant on the diagonal, being minimized there means
h(0, …, 0) ≤ h(μ) for all μ ∈ ℝⁿ.
-/

namespace OMA.S_mo_162664

open MeasureTheory ProbabilityTheory

/-- Standard normal density φ. -/
noncomputable def phi (t : ℝ) : ℝ := gaussianPDFReal 0 1 t

/-- Standard normal distribution function Φ. -/
noncomputable def Phi (t : ℝ) : ℝ := ∫ s in Set.Iic t, phi s

/-- The function h from the question, with integration bound c. -/
noncomputable def h (n : ℕ) (c : ℝ) (μ : Fin n → ℝ) : ℝ :=
  ∫ t in (-c)..c, phi t / Phi t * ∑ i : Fin n, ∏ j : Fin n, Phi (t + μ i - μ j)

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (c : ℝ), 0 < c → ∀ (μ : Fin n → ℝ),
      h n c (fun _ => 0) ≤ h n c μ := by
  sorry

end OMA.S_mo_162664
