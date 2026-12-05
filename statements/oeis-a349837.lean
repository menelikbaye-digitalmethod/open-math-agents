import Mathlib

/-!
# A349837: a(n) is the number of integers m > 1 such that sigma(m) = tau(m)^n, with a(1) = 1.

Source: https://oeis.org/A349837
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A349837 (Rémy Sigrist, Dec 01 2021): Conjecture: a(n) >
0 except for n = 76 and n = 81.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 3, 3, 3, 5, 4, 5, 5, 7, ...).
* sigma(m) is the sum and tau(m) the number of divisors of m. For n >= 2, a(n) > 0 says that an
  integer m > 1 with sigma(m) = tau(m)^n exists (a(1) = 1 by the convention of the name). `Except
  for n = 76 and n = 81` is rendered as an equivalence, for n >= 2: such an m exists if and only
  if n is neither 76 nor 81.
-/

namespace OMA.S_oeis_a349837

/-- The conjecture recorded in A349837. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ((∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card ^ n) ↔
    (n ≠ 76 ∧ n ≠ 81)) := by
  sorry

end OMA.S_oeis_a349837
