import Mathlib

/-!
# OEIS A378568: lowest weight of a rational fraction with denominator n

Source: https://oeis.org/A378568

Credit: @max-otc

Claim: the Kravitz–Sah conjecture that a(n) = O(log n), where a(n) is the minimum over 1 ≤ m < n of the sum of the partial quotients of the continued fraction of m/n.
Conventions: offset 1; the weight of m/n is the sum of the quotients in the Euclidean algorithm on (n, m), which equals the sum of the partial quotients of m/n. Non-reduced m/n is allowed (e.g. a(4) = 2 from 2/4 = 1/2). a(1) = 1 by the OEIS data, since there is no m with 1 ≤ m < 1.
-/

namespace OMA.S_oeis_a378568

/-- Sum of the quotients in the Euclidean algorithm on (a, b). -/
def cfWeight (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else a / b + cfWeight b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- A378568: lowest weight of m/n over 1 ≤ m < n, with a(1) = 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else sInf {w | ∃ m, 1 ≤ m ∧ m < n ∧ w = cfWeight n m}

theorem main : (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a378568
