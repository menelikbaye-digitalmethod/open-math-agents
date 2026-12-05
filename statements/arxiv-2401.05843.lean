import Mathlib

/-!
# No Salem number in (θ₃₁⁻¹, θ₁₂⁻¹)

Source: https://arxiv.org/abs/2401.05843
Credit: @max-otc

Conjecture: there is no Salem number in the open interval (θ₃₁⁻¹, θ₁₂⁻¹) = (1.08544..., 1.17295...),
where θ_n is the unique root in (0,1) of -1 + x + x^n.
Conventions: a Salem number is a real algebraic integer τ > 1 whose other conjugates
all have modulus ≤ 1, with at least one of modulus exactly 1 (so 1/τ is a conjugate).
θ_n is expressed by a root a in (0,1) of -1 + x + x^n (unique, so this is faithful).
Not stated here: the proved lower bound θ₃₁⁻¹ on Salem numbers.
-/

namespace OMA.S_arxiv_2401_05843

/-- τ is a Salem number: real algebraic integer > 1, all conjugates other than τ have
modulus ≤ 1, and at least one conjugate has modulus exactly 1. -/
def IsSalem (τ : ℝ) : Prop :=
  1 < τ ∧ IsIntegral ℤ τ ∧
  (∀ z : ℂ, z ∈ (minpoly ℤ τ).aroots ℂ → z ≠ (τ : ℂ) → ‖z‖ ≤ 1) ∧
  (∃ z : ℂ, z ∈ (minpoly ℤ τ).aroots ℂ ∧ ‖z‖ = 1)

theorem main : ∀ τ : ℝ, IsSalem τ → ∀ a b : ℝ,
    (0 < a ∧ a < 1 ∧ -1 + a + a ^ 31 = 0) →
    (0 < b ∧ b < 1 ∧ -1 + b + b ^ 12 = 0) →
    ¬ (a⁻¹ < τ ∧ τ < b⁻¹) := by
  sorry

end OMA.S_arxiv_2401_05843
