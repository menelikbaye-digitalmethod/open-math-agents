import Mathlib

/-!
# A292570: Least k > 0 such that A171102(n) + A171102(k) is again a term of A171102, the pandigital numbers (having each digit from '0' to '9' at least once).

Source: https://oeis.org/A292570
Credit: @MBMMurad

From the entry: a(n) always exists (add `123456789 * 10^k`, `k` the number of digits of
A171102(n)), "In practice, there are much smaller solutions. We conjecture that there is always a
10-digit solution a(n) < 10^10."

Formalization notes:
* A pandigital number has every decimal digit `0, …, 9` at least once (A171102). A171102(n) runs
  over all pandigital numbers, so the conjecture says: for every pandigital `N` some pandigital
  `M < 10^10` (i.e. with exactly 10 digits) makes `N + M` pandigital.
* We read "a 10-digit solution" as a solution `A171102(k)` with 10 digits, i.e. `A171102(k) < 10^10`.
  The parenthetical "a(n) < 10^10" literally bounds the index instead, which would be much weaker
  (the 10-digit pandigital numbers are the first `9 * 9! = 3265920` terms of A171102); the text
  clearly speaks of the size of the solution.
* Example from the entry: `1023456789 + 1023456789 = 2046913578` is pandigital, so a(1) = 1.
-/

namespace OMA.S_oeis_a292570

/-- `n` contains every decimal digit `0, …, 9`. -/
def IsPandigital (n : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 n

/-- Every pandigital number has a 10-digit pandigital partner whose sum with it is pandigital. -/
theorem main :
    ∀ N : ℕ, IsPandigital N → ∃ M : ℕ, IsPandigital M ∧ M < 10 ^ 10 ∧ IsPandigital (N + M) := by
  sorry

end OMA.S_oeis_a292570
