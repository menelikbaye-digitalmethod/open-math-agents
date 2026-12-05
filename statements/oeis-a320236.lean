import Mathlib

/-!
# OEIS A320236: log(a(n)) ~ Pi * sqrt(2*n*log(n)/3)

Source: https://oeis.org/A320236

Credit: @max-otc

The sequence a(n), n ≥ 0, has g.f. Product_{k,j≥1} 1/(1 - x^(k*j))^2, which equals Product_{m≥1} (1 - x^m)^(-2 d(m)) with d(m) the number of divisors of m.
The conjecture is that log(a(n)) is asymptotically equivalent to Pi * sqrt(2*n*log(n)/3) as n → ∞.
Convention: a(n) is the coefficient of x^n in the product truncated to m ≤ n, which is exact because factors with m > n do not affect that coefficient.
-/

namespace OMA.S_oeis_a320236

/-- The power series of 1/(1 - x^m): coefficient 1 at multiples of m, otherwise 0. -/
noncomputable def geom (m : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun i => if m ∣ i then 1 else 0

/-- A320236: coefficient of x^n in Product_{m≥1} (1/(1-x^m))^(2 d(m)), using only the factors m ≤ n. -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n, (geom m) ^ (2 * (Nat.divisors m).card))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a320236
