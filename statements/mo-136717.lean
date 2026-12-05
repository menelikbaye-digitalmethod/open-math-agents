import Mathlib

/-!
Source: https://mathoverflow.net/questions/136717

The question asks, for fixed Omega > 0 and delta > 0, for the largest constant A = A(delta)
such that the L1 norm on [-Omega, Omega] of every exponential sum with delta-separated real
frequencies t_k (indexed by the integers) dominates A times the l1 norm of its coefficients.
As the phrase A as a function of delta indicates, A is uniform over all delta-separated
sequences t. The coefficient sequences c are required to have summable absolute values:
otherwise the right-hand side is infinite and the series inside the integral is undefined.
-/

open Complex
open scoped Real

namespace OMA.S_mo_136717

/-- The real frequencies `t k` are pairwise at distance at least `δ`. -/
def Separated (δ : ℝ) (t : ℤ → ℝ) : Prop :=
  ∀ k l : ℤ, k ≠ l → δ ≤ |t k - t l|

theorem main : ∀ Ω : ℝ, 0 < Ω → ∀ δ : ℝ, 0 < δ →
    IsGreatest {A : ℝ | ∀ t : ℤ → ℝ, Separated δ t → ∀ c : ℤ → ℂ,
      Summable (fun k => ‖c k‖) →
        A * ∑' k, ‖c k‖ ≤
          ∫ f in (-Ω)..Ω, ‖∑' k, c k * exp (2 * π * I * t k * f)‖} 0 := by sorry

end OMA.S_mo_136717
