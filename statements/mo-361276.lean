import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Solutions of the differential equation f' = (f⁻¹)^[n]

Source: https://mathoverflow.net/questions/361276
Credit: @yhay81

The question considers the equation `f' = (f⁻¹)^[n]`, where `^[n]` is the `n`-fold iterate,
and tries the ansatz `f(x) = a x^b`. Equating powers gives `b - 1 = 1 / b^n`, that is
`b^(n+1) - b^n - 1 = 0`, and the question notes that this polynomial always has a positive
root, "so there is always this solution". The domain is left to the reader; here it is
`(0, ∞)`.

Stated here: for every `n ≥ 1` there are `a > 0` and `b > 0` with `b^(n+1) - b^n - 1 = 0` such
that `f(x) = a x^b` solves the equation on `(0, ∞)`: the function `g(y) = (y / a)^(1/b)` is the
inverse of `f` on `(0, ∞)`, and `f'(x) = g^[n](x)` for every `x > 0`.

Not stated: the question's formula `a = b^(-b²/(b²+b+1))`, which is the value for `n = 2`
(for general `n` the coefficient is different), and the question of what other solutions
there are.
-/

namespace OMA.S_mo_361276

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ^ (n + 1) - b ^ n - 1 = 0 ∧
      (∀ x : ℝ, 0 < x → (a * x ^ b / a) ^ (1 / b) = x) ∧
      (∀ y : ℝ, 0 < y → a * ((y / a) ^ (1 / b)) ^ b = y) ∧
      ∀ x : ℝ, 0 < x →
        HasDerivAt (fun t : ℝ => a * t ^ b) ((fun y : ℝ => (y / a) ^ (1 / b))^[n] x) x := by
  sorry

end OMA.S_mo_361276
