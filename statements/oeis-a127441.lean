import Mathlib

/-!
# A127441: numbers `n` such that between `n` and `n+sqrt(n)` there are no primes

Source: https://oeis.org/A127441
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A127441 lists the numbers `n` such that between `n` and `n+sqrt(n)` there are no primes:
3, 7, 8, 13, 23, 24, 31, 113, 114, 115, 116.

Conjecture (Chai Wah Wu, Mar 08 2019, in a comment of the entry): most likely there are no
further terms (a twelfth term, if it exists, exceeds 6787988999657777797).

Formalization notes:
* The listed terms are exactly the `n` with no prime `p` such that `n < p <= n + sqrt(n)`
  (this convention is the one that excludes 1 and includes 3); a sieve finds no other such
  `n` up to `2*10^6`.
* The statement: for every `n > 116` there is a prime `p` with `n < p <= n + sqrt(n)`. For
  `n > 116` the choice between `<=` and `<` on the right is immaterial: `n + sqrt(n)` is an
  integer only when `n = k^2`, and then it equals `k(k+1)`, which is not prime.
-/

namespace OMA.S_oeis_a127441

/-- For every `n > 116` there is a prime `p` with `n < p ≤ n + √n`. -/
theorem main :
    ∀ n : ℕ, 116 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) := by
  sorry

end OMA.S_oeis_a127441
