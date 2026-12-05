import Mathlib

/-!
# Infinitely many primes in two decimal families

Source: https://oeis.org/A380984.
This states the entry's infinitude conjectures for its two indicated
prime families, A076850 and A096507. The displayed divisions are exact
for the positive exponents used here.
-/

namespace OMA.S_oeis_a380984

theorem main :
    {k : ℕ | 0 < k ∧ ((10 ^ k + 2) / 6).Prime}.Infinite ∧
    {k : ℕ | 0 < k ∧ ((2 * 10 ^ k + 1) / 3).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a380984
