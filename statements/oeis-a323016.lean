import Mathlib

/-!
# A323016: ordered partitions of `24 n + 4` into four squares of primes

Source: https://oeis.org/A323016
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A323016(n) is the number of ordered partitions of `24 n + 4` into four squares of primes
(offset 0): 0, 0, 0, 0, 1, 4, 6, 4, 5, 12, 16, 16, ...

Conjecture (OEIS comment): `a(n) > 0` for all `n >= 4` (checked there for `4 <= n <= 2*10^4`).

Formalization notes:
* The primes are the primes `p >= 5`. This is what the entry computes: its generating function
  is `(Sum_{primes p >= 5} x^((p^2-1)/24))^4`, and its terms `a(2) = a(3) = 0` exclude
  `52 = 3^2 + 3^2 + 3^2 + 5^2` and `76 = 3^2 + 3^2 + 3^2 + 7^2`. With that reading the count
  below reproduces all listed terms.
* The stronger conjecture of the same comment (`lim inf a(n) = +oo`) is not stated here.
-/

namespace OMA.S_oeis_a323016

/-- For `n ≥ 4`, `24 n + 4` is a sum of four squares of primes `≥ 5`. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n → ∃ p q r s : ℕ,
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
        24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  sorry

end OMA.S_oeis_a323016
