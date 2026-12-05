import Mathlib

/-!
# A270413: Numbers m such that sigma(m-1) is a prime.

Source: https://oeis.org/A270413
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A270413 (Jaroslav Krizek, Mar 16 2016), second
conjecture: Conjecture: 31 is the only prime p such that p = sigma(x-1) = sigma(y-1) for distinct
numbers x and y; 31 = sigma(17-1) = sigma(26-1).

Conventions:
* The sequence has offset 1 (data 3, 5, 10, 17, 26, 65, 290, 730, 1682, 2402, 3482, 4097, ...).
* sigma(m) is the sum of the divisors of m (`∑ d ∈ m.divisors, d`); x and y are positive integers
  (the terms m of the sequence are positive, and sigma(0) = 0 is not prime in any case), and x - 1
  is not truncated. The statement says that any prime p with p = sigma(x-1) = sigma(y-1) for
  distinct x, y is 31 (that 31 has this property is the displayed example, not part of the claim).
-/

namespace OMA.S_oeis_a270413

/-- The conjecture recorded in A270413. -/
theorem main : ∀ p x y : ℕ, p.Prime → 1 ≤ x → 1 ≤ y → x ≠ y → ∑ d ∈ (x - 1).divisors, d = p →
    ∑ d ∈ (y - 1).divisors, d = p → p = 31 := by
  sorry

end OMA.S_oeis_a270413
