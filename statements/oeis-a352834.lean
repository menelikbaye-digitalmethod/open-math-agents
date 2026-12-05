import Mathlib

/-!
# OEIS A352834: least k > 0 with denominator(d(k*n)/(k*n)) = n

Source: https://oeis.org/A352834
Credit: @max-otc

Claim (conjecture on the site): a(n) = O(n^(1/3)) as n tends to infinity.
Conventions: offset 1, a(n) is the least k > 0 such that the denominator of d(k*n)/(k*n) (in lowest terms) equals n, and 0 if no such k exists. This is `sInf` on ℕ, which is 0 on the empty set. d is the number of divisors.
-/

namespace OMA.S_oeis_a352834

/-- A352834: least k > 0 with denominator of d(k*n)/(k*n) equal to n, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (((Nat.divisors (k * n)).card : ℚ) / ((k * n : ℕ) : ℚ)).den = n}

theorem main :
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a352834
