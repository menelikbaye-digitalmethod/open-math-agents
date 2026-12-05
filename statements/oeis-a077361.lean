import Mathlib

/-!
# A077361: smallest n-digit prime whose external digits and internal digits both form primes

Source: https://oeis.org/A077361
Credit: @max-otc

Conjecture: a(n) ≠ 0 for all n > 2.
Conventions: offset 0. For n ≥ 3, an n-digit prime p qualifies when the number 10*(first digit)+(last digit)
is prime and the number formed by the n-2 internal digits (leading zeros allowed, so 02 is 2) is prime.
a(n) is the least such p, or 0 if none exists. a(n) = 0 for n < 3 (as in the data).
-/

namespace OMA.S_oeis_a077361

/-- p has exactly n digits, is prime, the external digits form a prime, and the internal digits form a prime. -/
def Good (n p : ℕ) : Prop :=
  10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧ p.Prime ∧
  (10 * (p / 10 ^ (n - 1)) + p % 10).Prime ∧
  ((p % 10 ^ (n - 1)) / 10).Prime

/-- A077361: least good n-digit prime (sInf of the empty set is 0), and 0 for n < 3. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n < 3 then 0 else sInf {p | Good n p}

/-- No entry is zero for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a077361
