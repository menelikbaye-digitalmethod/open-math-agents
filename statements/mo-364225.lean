import Mathlib

/-!
# On Glaeser's result for the square-root of a smooth non-negative function

Source: https://mathoverflow.net/questions/364225

MathOverflow #364225 recalls Glaeser's theorem (`√f` is `C^1` for any non-negative `C^∞`
function `f : ℝ → ℝ` flat at its zeroes, though not necessarily `C^2`) and asks:
* Question 1: Is it possible to find such an `f` for which `√f` is not twice differentiable
  at a point? (Answer: No — `√f` is always twice differentiable everywhere.)
* Question 2: Is it possible to find such an `f` for which no `C^2` real-valued function
  `g : ℝ → ℝ` satisfies `f = g ^ 2`? (Answer: Yes — e.g.
  `f(t) = sin(1/t)^2 * exp(-1/t) + exp(-2/t)` for `t > 0` and `0` for `t ≤ 0`.)

## Encoding

* A non-negative `C^∞` function flat at its zeroes is `f : ℝ → ℝ` satisfying
  `ContDiff ℝ (⊤ : ℕ∞) f`, `∀ x, 0 ≤ f x`, and
  `∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0`.
* Twice differentiability of `h : ℝ → ℝ` everywhere is
  `Differentiable ℝ h ∧ ∀ x, DifferentiableAt ℝ (deriv h) x`.
* A `C^2` real square root is `g : ℝ → ℝ` with `ContDiff ℝ 2 g` and `∀ x, f x = g x ^ 2`.
-/

namespace OMA.S_mo_364225

/-- **MathOverflow #364225** (Questions 1 and 2):
1. For every non-negative `C^∞` function `f : ℝ → ℝ` that is flat at its zeroes, `√(f x)`
   is differentiable everywhere and `deriv (fun x => √(f x))` is differentiable at every `x`.
2. There exists a non-negative `C^∞` function `f : ℝ → ℝ` flat at its zeroes that admits no
   `C^2` function `g : ℝ → ℝ` with `f x = g x ^ 2` for all `x`. -/
theorem main :
    (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → (∀ x, 0 ≤ f x) →
        (∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0) →
        Differentiable ℝ (fun x => √(f x)) ∧
          ∀ x, DifferentiableAt ℝ (deriv (fun t => √(f t))) x) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x, 0 ≤ f x) ∧
        (∀ x, f x = 0 → ∀ k : ℕ, iteratedDeriv k f x = 0) ∧
        ¬ ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ x, f x = g x ^ 2) := by
  sorry

end OMA.S_mo_364225
