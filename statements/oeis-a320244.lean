import Mathlib

/-!
# OEIS A320244: asymptotic conjecture

Source: https://oeis.org/A320244
Credit: @max-otc

a(n) is the coefficient of x^n in Product_{k,j>=1} (1 + x^(k*j))^2 / (1 - x^(k*j)).
Grouping by m = k*j, this equals Product_{m>=1} ((1 + x^m)^2 / (1 - x^m))^(d(m)), with d(m) the number of divisors of m.
Offset 0. The product is truncated to m <= n, which is exact for the coefficient of x^n.
Conjecture: log(a(n)) ~ Pi * sqrt(2*n*log(n)/3) as n tends to infinity.
-/

namespace OMA.S_oeis_a320244

open PowerSeries Filter Asymptotics

/-- The power series 1/(1 - x^m) = sum_i x^(m*i), over ℕ. -/
noncomputable def geom (m : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk (fun i => if m ∣ i then 1 else 0)

/-- a n = coefficient of x^n in Product_{m=1}^{n} ((1+x^m)^2/(1-x^m))^(d m). -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n,
      (((1 + (PowerSeries.X : PowerSeries ℕ) ^ m) ^ 2 * geom m) ^ (Nat.divisors m).card))

theorem main :
    (fun n : ℕ => Real.log (a n : ℝ)) ~[atTop]
      (fun n : ℕ => Real.pi * Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a320244
