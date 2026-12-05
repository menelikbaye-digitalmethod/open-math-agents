import Mathlib

/-!
# An odd n with sigma(sigma(n)) = sigma(sigma(n) - n) + sigma(n)?

Source: https://mathoverflow.net/questions/368284
Credit: @jarrettbranch

The question (title): *Is there a positive odd n such that
σ(σ(n)) = σ(σ(n)-n) + σ(n)?* (Here `σ` is the sum of divisors; the body discusses the commuting
relation `f(g(n)) = g(f(n))` for `f = σ` and `g = σ - id`, cf. A291881.)

Conventions:
* `σ` is `ArithmeticFunction.sigma 1`. For `n = 1` the argument `σ(1) - 1 = 0` is outside the
  domain of `σ` (Mathlib's `σ(0) = 0` would make `n = 1` a degenerate solution), so the question is
  read for odd `n > 1`, where `σ(n) - n ≥ 1`.
* The question asks whether such `n` exists. `main` states existence. A disproof (the negation)
  would show that none exists.
-/

namespace OMA.S_mo_368284

/-- The question of mo-368284, stated as existence: some odd `n > 1` has
`σ(σ(n)) = σ(σ(n) - n) + σ(n)`. -/
theorem main : ∃ n : ℕ, 1 < n ∧ Odd n ∧
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =
      ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n - n) + ArithmeticFunction.sigma 1 n := by
  sorry

end OMA.S_mo_368284
