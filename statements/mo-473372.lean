import Mathlib

/-!
# Critical points between consecutive roots on the unit circle

Source: https://mathoverflow.net/questions/473372
Credit: @MBMMurad

Motivated by Soundararajan's result on zeros of ζ' between consecutive zeros of ζ, the asker asks:
"Suppose p(z) is degree n with all its roots on the unit circle. Let exp(iθ⁻), exp(iθ⁺) be
consecutive roots, in the obvious sense of the counterclockwise orientation on the unit circle. Is
there a theorem that p'(z) has at most one root on the angular sector
{θ⁻ ≤ arg(z) ≤ θ⁺, 1 - 1/n < |z| < 1}?" We state the positive answer.

Conventions: p ∈ ℂ[X] has degree n ≥ 1 and all its roots have modulus 1. Consecutive roots are
given by angles θ⁻ < θ⁺ ≤ θ⁻ + 2π with p(e^{iθ⁻}) = p(e^{iθ⁺}) = 0 and no root e^{iφ} for
θ⁻ < φ < θ⁺ (this also covers arcs through the argument cut, and θ⁺ = θ⁻ + 2π when p has a single
distinct root). The sector is {r e^{iφ} : 1 - 1/n < r < 1, θ⁻ ≤ φ ≤ θ⁺}. Roots of p' are counted
with multiplicity. A comment points to Ge-Gonek (IMRN 2024) on critical points of such polynomials.
-/

namespace OMA.S_mo_473372

open Complex Polynomial

/-- The sector `{r e^{iφ} : 1 - 1/n < r < 1, θ⁻ ≤ φ ≤ θ⁺}`. -/
def sector (n : ℕ) (θm θp : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, 1 - 1 / (n : ℝ) < r ∧ r < 1 ∧ θm ≤ φ ∧ φ ≤ θp ∧ z = r * exp (φ * I)}

/-- `p'` has at most one root (with multiplicity) in the sector between consecutive roots. -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ p : ℂ[X], p.natDegree = n → (∀ z ∈ p.roots, ‖z‖ = 1) →
    ∀ θm θp : ℝ, θm < θp → θp ≤ θm + 2 * Real.pi →
      p.IsRoot (exp (θm * I)) → p.IsRoot (exp (θp * I)) →
      (∀ φ : ℝ, θm < φ → φ < θp → ¬ p.IsRoot (exp (φ * I))) →
      (open Classical in (p.derivative.roots.filter (· ∈ sector n θm θp)).card) ≤ 1 := by
  sorry

end OMA.S_mo_473372
