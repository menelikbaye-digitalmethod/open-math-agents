import Mathlib

/-!
# A309358: numbers `k` such that `10^k + 1` is a semiprime

Source: https://oeis.org/A309358
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A309358 lists the numbers `k` such that `10^k + 1` is a semiprime:
4, 5, 6, 7, 8, 19, 31, 53, 67, 293, 586, 641, 922, 2137, 3011.

Conjecture (M. F. Hasler, Jul 30 2019, in a comment of the entry): `10^k + 1` is composite
unless `k` is a power of 2, and it can be conjectured that it is composite for all `k > 2`.

Formalization notes:
* The statement is that `10^k + 1` is not prime for any `k > 2` (the number is larger than 1,
  so not prime means composite). The primes of this form are 2, 11 and 101, for
  `k = 0, 1, 2`.
-/

namespace OMA.S_oeis_a309358

/-- `10^k + 1` is composite for every `k > 2`. -/
theorem main : ∀ k : ℕ, 2 < k → ¬ (10 ^ k + 1).Prime := by
  sorry

end OMA.S_oeis_a309358
