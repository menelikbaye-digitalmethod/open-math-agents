import Mathlib

/-!
# OEIS A329024: constant term of ((x^3+x+1/x+1/x^3)(y^3+y+1/y+1/y^3) - (x+1/x)(y+1/y))^(2n)

Source: https://oeis.org/A329024
Credit: @max-otc

Claim: a(n) ~ 3 * 144^n / (19 * Pi * n) as n tends to infinity.
Conventions: offset 0. After the cancellation, the polynomial is the sum of the 12 monomials
x^a y^b with (|a|,|b|) in {(3,3),(3,1),(1,3)}, all with coefficient 1. So a(n) is the number of
sequences of 2n such steps in Z^2 that sum to (0,0).
-/

namespace OMA.S_oeis_a329024

/-- The 12 steps (a,b) with (|a|,|b|) equal to (3,3), (3,1) or (1,3). -/
def steps : Finset (ℤ × ℤ) :=
  {(3, 3), (3, -3), (-3, 3), (-3, -3), (3, 1), (3, -1), (-3, 1), (-3, -1),
   (1, 3), (1, -3), (-1, 3), (-1, -3)}

/-- a(n): number of 2n-step closed walks from the origin using the steps above. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {w : Fin (2 * n) → steps // ∑ i, ((w i : steps) : ℤ × ℤ) = 0}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 3 * (144 : ℝ) ^ n / (19 * Real.pi * n)) := by
  sorry

end OMA.S_oeis_a329024
