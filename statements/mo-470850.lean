import Mathlib

/-!
# Closed form expression for A099398

Source: https://mathoverflow.net/questions/470850
Credit: @zarnab222-dev

The source proposes, with lambda = 1 and k = 2, the expression
lambda (2n)! / ( n! (n+1)! (k n - 1) (2^n - sum_(p=0..n+1) floor((n+1)! / (2 p! (n-p+1)!))) )
and reports its values for n = 1, ..., 15 as
1, 1/3, 1, 1, 7/3, 3, 33, 143/3, 143, 221, 4199/3, 2261, 7429, 37145/3, 334305.
This states that the expression takes exactly these values for n = 1, ..., 15 (the reported list).
Conventions: the expression is computed in Q; the floor of the positive rational (n+1)!/(2 p! (n-p+1)!)
is the natural-number quotient, and n - p + 1 >= 0 for p <= n + 1.
-/

namespace OMA.S_mo_470850

/-- The sum of floor((n+1)! / (2 p! (n-p+1)!)) over p = 0, ..., n+1. -/
def s (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n + 2), (n + 1).factorial / (2 * p.factorial * (n + 1 - p).factorial)

/-- The proposed expression with lambda = 1 and k = 2. -/
def A (n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) /
    ((n.factorial : ℚ) * ((n + 1).factorial : ℚ) * (2 * (n : ℚ) - 1) * ((2 : ℚ) ^ n - (s n : ℚ)))

theorem main : (List.range 15).map (fun i => A (i + 1)) =
    [1, 1 / 3, 1, 1, 7 / 3, 3, 33, 143 / 3, 143, 221, 4199 / 3, 2261, 7429, 37145 / 3, 334305] := by
  sorry

end OMA.S_mo_470850
