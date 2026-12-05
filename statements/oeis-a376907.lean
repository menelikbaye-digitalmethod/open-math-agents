import Mathlib

/-!
# A376907: least n-digit cuban prime, ratio conjecture

Source: https://oeis.org/A376907
Credit: @max-otc

The sequence a(n) is the least n-digit cuban prime, offset 1. A cuban prime is a prime of the form 3y^2+3y+1 (that is, (x^3-y^3)/(x-y) with x=y+1).
The conjecture is that a(n+1)/a(n) ~ 10, read as the ratio tending to 10 as n tends to infinity.
Conventions: digits are decimal, and the ratio is taken in the reals.
-/

namespace OMA.S_oeis_a376907

/-- a n is the least n-digit cuban prime (a prime of the form 3y^2+3y+1 with exactly n decimal digits). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (∃ y : ℕ, p = 3 * y ^ 2 + 3 * y + 1) ∧ (Nat.digits 10 p).length = n}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a376907
