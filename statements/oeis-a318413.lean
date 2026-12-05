import Mathlib

/-!
# OEIS A318413: log(a(n)) asymptotics

Source: https://oeis.org/A318413

Credit: @max-otc

Claim: a(n) is the coefficient of x^n in Product_{i,j,k>=1} 1/(1 - x^(i*j*k))^(i*j*k), which equals Product_{m>=1} 1/(1 - x^m)^(m*tau_3(m)).
Conjecture (Kotesovec): log(a(n)) ~ (3*Zeta(3))^(1/3) * log(n)^(2/3) * n^(2/3) / 2.
Conventions: offset 0, and a is computed over ℚ from the product truncated to m ≤ n, which does not change the coefficient of x^n. tau_3(m) is the sum over d | m of the number of divisors of d.
-/

namespace OMA.S_oeis_a318413

open PowerSeries

/-- tau_3(m) = number of ordered triples (i,j,k) with i*j*k = m, i.e. sum over d | m of tau(d). -/
def tau3 (m : ℕ) : ℕ := ∑ d ∈ Nat.divisors m, (Nat.divisors d).card

/-- a(n) = coefficient of x^n in Product_{m>=1} (1 - x^m)^(-(m * tau_3(m))), truncated to m ≤ n. -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n, ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^ (m * tau3 m))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => (3 * (riemannZeta 3).re) ^ ((1 : ℝ) / 3)
        * (Real.log n) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / 2) := by
  sorry

end OMA.S_oeis_a318413
