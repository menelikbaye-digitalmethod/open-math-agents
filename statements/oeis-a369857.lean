import Mathlib

/-!
# OEIS A369857: Hamming weight of 7^n

Source: https://oeis.org/A369857

Credit: @max-otc

Claim: a(n)/n tends to log_4(7) = log 7 / log 4 as n tends to infinity, where a(n) is the number of nonzero bits in the binary expansion of 7^n.
Conventions: offset 0, a(0) = 1 (7^0 = 1); a(n) is the count of 1s in Nat.digits 2 (7^n); the quotient is taken in ℝ.
Not stated here: the informal remark 'about half of the bits of 7^n are nonzero'.
-/

namespace OMA.S_oeis_a369857

/-- Number of nonzero bits of 7^n. -/
def a (n : ℕ) : ℕ := ((Nat.digits 2 (7 ^ n)).filter (fun d => d = 1)).length

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop
    (nhds (Real.log 7 / Real.log 4)) := by
  sorry

end OMA.S_oeis_a369857
