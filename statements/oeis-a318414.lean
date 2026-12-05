import Mathlib

/-!
# OEIS A318414: expansion of Product_{i,j,k>=1} (1 + x^(i*j*k))^(i*j*k)

Source: https://oeis.org/A318414
Credit: @max-otc

Claim (Kotesovec's conjecture): log(a(n)) ~ 3^(2/3) * Zeta(3)^(1/3) * log(n)^(2/3) * n^(2/3) / 2^(5/3).
Conventions: offset 0. The product over (i,j,k) is regrouped as a product over m >= 1 of (1+x^m)^(m*tau_3(m)),
where tau_3(m) is the number of ordered triples (i,j,k) with i*j*k = m. Only factors m <= n affect the
coefficient of x^n, so a(n) is read off a finite product. Zeta(3) is the real part of the Riemann zeta function at 3.
-/

namespace OMA.S_oeis_a318414

/-- Number of ordered triples (i,j,k) of positive integers with i*j*k = m. -/
def tau3 (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, (Nat.divisors (m / d)).card

/-- a(n) = coefficient of x^n in the product over m = 1..n of (1+x^m)^(m*tau3 m). -/
noncomputable def a (n : ℕ) : ℕ :=
  (∏ m ∈ Finset.Icc 1 n, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).coeff n

/-- Zeta(3) as a real number. -/
noncomputable def zeta3 : ℝ := (riemannZeta 3).re

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3)
        * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a318414
