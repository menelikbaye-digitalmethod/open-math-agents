import Mathlib

/-!
# Higher Airy functions: an exponentially decreasing solution of f^(n)(x) = (-1)^n x^a f(x)

Source: https://mathoverflow.net/questions/394533
Credit: Sudharsan Rajendiran

For a real `a > 0`, the asker's numerical experiments suggest that the equation
`f^(n)(x) = (-1)^n x^a f(x)` has a unique solution on `ℝ_+` with
`f(x) ∼ x^(-β) exp(-x^α / α)` as `x → ∞`, where `α = 1 + a/n` and `β = a/(2n)`
(for `n = 2`, `a = 1` this is the Airy function, suitably normalised). We state this conjecture.

Formalisation conventions:
* We assume `n ≥ 2`. For `n = 1` every solution is a constant multiple of `exp(-x^α/α)`, and none of
  them is asymptotic to `x^(-a/2) exp(-x^α/α)`, so the claim as written needs `n ≥ 2` (the asker's
  context, generalising the Airy equation, is higher order).
* Solutions are real functions that are `n` times continuously differentiable on `(0, ∞)`, with the
  equation holding at every `x > 0` (derivatives taken within `(0, ∞)`); `x^a` is `Real.rpow`.
* `∼` is `Asymptotics.IsEquivalent` at `+∞` (ratio tending to `1`).
* Uniqueness is uniqueness on `(0, ∞)`: any other such solution agrees with `f` on `(0, ∞)`.
-/

namespace OMA.S_mo_394533

/-- The comparison function `x^(-β) exp(-x^α / α)` with `α = 1 + a/n`, `β = a/(2n)`. -/
noncomputable def profile (n : ℕ) (a : ℝ) (x : ℝ) : ℝ :=
  x ^ (-(a / (2 * n))) * Real.exp (-(x ^ (1 + a / n)) / (1 + a / n))

/-- `f` solves `f^(n)(x) = (-1)^n x^a f(x)` on `(0, ∞)` with the stated asymptotics at `+∞`. -/
def IsHigherAiry (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n f (Set.Ioi 0) ∧
    (∀ x : ℝ, 0 < x → iteratedDerivWithin n f (Set.Ioi 0) x = (-1) ^ n * x ^ a * f x) ∧
    Asymptotics.IsEquivalent Filter.atTop f (profile n a)

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a →
      ∃ f : ℝ → ℝ, IsHigherAiry n a f ∧
        ∀ g : ℝ → ℝ, IsHigherAiry n a g → Set.EqOn g f (Set.Ioi 0) := by
  sorry

end OMA.S_mo_394533
