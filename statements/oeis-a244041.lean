import Mathlib

/-!
# OEIS A244041: sum of digits of n in base 4/3

Source: https://oeis.org/A244041

Credit: @max-otc

Claim: a(n) >> log n, hence a(n) ≍ log n, i.e. a is Theta(log n) as n tends to infinity.
Conventions: offset 0. The base 4/3 expansion writes n = d + (4/3) m with d in {0,1,2,3}
and m a natural number, so d = n mod 4 and m = 3 * (n / 4). Then a(0) = 0 and
a(n) = n mod 4 + a(3 * (n / 4)). This recursion reproduces the listed data (checked for n = 1..8).
The conjecture is stated as IsTheta, which contains both the lower bound (the conjecture) and the upper bound (already known).
-/

namespace OMA.S_oeis_a244041

/-- Sum of digits of n in base 4/3: peel off the last digit n mod 4, then continue with 3 * (n / 4). -/
def a (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 4 + a (3 * (n / 4))
termination_by n
decreasing_by omega

theorem main : Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a244041
