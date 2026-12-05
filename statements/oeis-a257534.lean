import Mathlib

/-!
# OEIS A257534: n and n^2 both have smallest digit 4 and largest digit 7

Source: https://oeis.org/A257534
Credit: Sudharsan Rajendiran

A257534 lists the numbers `n` such that the decimal expansions of both `n` and `n^2` have 4 as the
digit with the smallest value and 7 as the digit with the largest value (data 74, 74476,
74474476). Jon E. Schoenfield (Jun 2015) conjectures that `a(4)` does not exist (searches by
Giovanni Resta, Schoenfield and Chai Wah Wu show `a(4) > 7.44 * 10^36` if it exists).

Conventions: `P1 k` says every decimal digit of `k` lies in `[4, 7]` and both 4 and 7 occur. The
conjecture is that the three known terms are all terms.
-/

namespace OMA.S_oeis_a257534

/-- The smallest decimal digit of `k` is 4 and the largest is 7. -/
def P1 (k : ℕ) : Prop :=
  (∀ d ∈ Nat.digits 10 k, 4 ≤ d ∧ d ≤ 7) ∧ 4 ∈ Nat.digits 10 k ∧ 7 ∈ Nat.digits 10 k

theorem main : ∀ n : ℕ, (P1 n ∧ P1 (n ^ 2)) ↔ n ∈ ({74, 74476, 74474476} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a257534
