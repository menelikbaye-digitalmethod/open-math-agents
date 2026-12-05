import Mathlib

/-!
# OEIS A330445: asymptotics of e.g.f. Sum_{k>=1} log(1 + (exp(x) - 1)^k)/k

Source: https://oeis.org/A330445
Credit: @max-otc

Claim: a(n) ~ (n-1)! / (log 2)^(n-1) as n → ∞, where a(n) = n! [x^n] Sum_{k>=1} log(1 + (exp(x)-1)^k)/k.
Conventions: offset 0. Since exp(x)-1 has order 1, log(1+u^k) = Sum_{m>=1} (-1)^(m+1) u^(k m)/m, and only k, m ≤ n affect the coefficient of x^n, so the sums are truncated at n (exact for the n-th coefficient).
The exponent and factorial use natural subtraction n-1, harmless for large n.
-/

namespace OMA.S_oeis_a330445

open PowerSeries Filter Asymptotics

/-- a(n) = n! * [x^n] Sum_{k,m>=1} (-1)^(m+1)/(k m) * (exp(x)-1)^(k m), truncated at k,m ≤ n. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n
    (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
      PowerSeries.C (((-1 : ℚ) ^ (m + 1)) / ((k : ℚ) * (m : ℚ))) *
        ((PowerSeries.exp ℚ - 1) ^ (k * m)))

theorem main :
    (fun n : ℕ => ((a n : ℚ) : ℝ)) ~[atTop]
      (fun n : ℕ => ((n - 1).factorial : ℝ) / (Real.log 2) ^ (n - 1)) := by
  sorry

end OMA.S_oeis_a330445
