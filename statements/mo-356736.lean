import Mathlib

/-!
# If `n + φ(n)` divides `σ(n)` and `n ≠ 2`, is `n` a multiple of `6`?

Source: https://mathoverflow.net/questions/356736
Credit: @raphaelcharriez

Status: open question (MathOverflow, 2020-04-06; no answer).

The question: if `n ≠ 2` and `(n + φ(n)) ∣ σ(n)`, is it then necessarily true that `6 ∣ n`?
Here `σ` is the sum-of-divisors function and `φ` is Euler's totient.

The solutions listed in the question are `n = 2, 456, 828, 7584, 33462, 1357440, 1596048,
1964544, 19800384, 26211264, 31451136, …`. All of them except `2` are multiples of `6`. A comment
notes an infinite family: if `p = 5·2^(d-1) - 1` is prime, then `n = 2^d·3p` satisfies
`σ(n) = 2(n + φ(n))`. A local sieve finds exactly the solutions above below `10⁸`, and no
counterexample.

Formalization notes:
* `σ(n)` is `ArithmeticFunction.sigma 1 n` and `φ(n)` is `Nat.totient n`; divisibility is in `ℕ`.
* The question is about positive integers, so `0 < n` is assumed. (At `n = 0` both sides are
  degenerate: `0 ∣ σ 0 = 0` and `6 ∣ 0`, so including it would change nothing.)
* `n = 1` is not a solution (`2 ∤ 1`), so no other exception is needed.
-/

namespace OMA.S_mo_356736

/-- The affirmative answer: every positive `n ≠ 2` with `(n + φ(n)) ∣ σ(n)` is a multiple of `6`. -/
theorem main : ∀ n : ℕ, 0 < n → n ≠ 2 →
    (n + n.totient) ∣ ArithmeticFunction.sigma 1 n → 6 ∣ n := by
  sorry

end OMA.S_mo_356736
