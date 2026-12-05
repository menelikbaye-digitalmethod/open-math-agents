import Mathlib

/-!
# Congruences between hypergeometric functions coming from modular forms

Source: https://mathoverflow.net/questions/471521
Credit: @zarnab222-dev

This states the case p < 50 of the source's claim. The source considers the formal power series
2F1(1/12,5/12;1;z)^24 - 2F1(1/12,7/12;1;z)^24 = -z/3 - z^2/2 - ... and says: for p >= 5 the
coefficient of z^(p-1) is divisible by p. Stated here: for every prime p with 5 <= p < 50, the
coefficient of z^(p-1) of that series, a rational number in lowest terms, has numerator divisible
by p (its denominator is then prime to p, so this is p-adic divisibility). Here 2F1(a,b;1;z) is
the series with coefficients (a)_n (b)_n / (n!)^2, built by the recursion in hypCoeff.
-/

namespace OMA.S_mo_471521

/-- The n-th coefficient (a)_n (b)_n / (n!)^2 of 2F1(a,b;1;z). -/
def hypCoeff (a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => hypCoeff a b n * ((a + n) * (b + n) / ((n + 1 : ℚ) ^ 2))

/-- The formal power series 2F1(a,b;1;z) over the rationals. -/
def F (a b : ℚ) : PowerSeries ℚ := PowerSeries.mk (hypCoeff a b)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → p < 50 →
    (p : ℤ) ∣ (PowerSeries.coeff (p - 1) (F (1 / 12) (5 / 12) ^ 24 - F (1 / 12) (7 / 12) ^ 24)).num := by
  sorry

end OMA.S_mo_471521
