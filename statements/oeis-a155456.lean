import Mathlib

/-!
# A155456: Gladkovskii's continued fraction

Source: https://oeis.org/A155456
Credit: @ivillar

Status: open conjecture (Sergei N. Gladkovskii, Nov 19 2013).

A155456 (offset 0): write (1+1/x)*log(1+x) = Sum c(n)*x^n; then a(n) = (n+1)!*c(n);
data -1, -1, 1, -2, 6, -24, 120, -720, 5040, -40320, ...

Conjecture (Sergei N. Gladkovskii, Nov 19 2013): G.f.: T(0)*x^2/(1+2*x) - 1 - x, where
T(k) = 1 - x^2*(k+1)*(k+2)/(x^2*(k+1)*(k+2) - (1+2*x*(k+1))*(1+2*x*(k+2))/T(k+1)) (continued fraction).

Formalization notes:
* The data and the Mathematica program of the entry use -(1+1/x)*log(1+x) (the name omits this sign;
  with the name's sign every term would be negated). We follow the data: c(n) = [x^n] of
  -(1 + 1/x)*log(1+x), where log(1+x) is the series sum_{m>=1} (-1)^(m+1)*x^m/m, so
  c(n) = -([x^n] log(1+x) + [x^(n+1)] log(1+x)); a(n) = (n+1)!*c(n).
* The continued fraction is given by its tails, formal power series over ℚ, one per division:
  W k = (1+2*(k+1)*x)*(1+2*(k+2)*x)/T(k+1), Z k = x^2*(k+1)*(k+2)/(x^2*(k+1)*(k+2) - W k) and
  T k = 1 - Z k, each division a/b being encoded as the equation (a/b)*b = a. This system determines T,
  W, Z uniquely.
* The g.f. identity A(x) = T(0)*x^2/(1+2*x) - 1 - x is stated after multiplying by 1+2*x.
-/

namespace OMA.S_oeis_a155456

open PowerSeries

/-- The series of log(1+x): sum over m >= 1 of (-1)^(m+1) x^m / m. -/
noncomputable def logOnePlus : ℚ⟦X⟧ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (-1) ^ (m + 1) / (m : ℚ))

/-- c(n) = [x^n] of -(1 + 1/x)*log(1+x). -/
noncomputable def c (n : ℕ) : ℚ := -(coeff n logOnePlus + coeff (n + 1) logOnePlus)

/-- A155456: a(n) = (n+1)!*c(n). -/
noncomputable def a (n : ℕ) : ℚ := ((n + 1).factorial : ℚ) * c n

/-- Gladkovskii's continued fraction for A155456. -/
theorem main : ∀ T W Z : ℕ → ℚ⟦X⟧,
    (∀ k : ℕ, W k * T (k + 1) =
      (1 + C (2 * ((k : ℚ) + 1)) * X) * (1 + C (2 * ((k : ℚ) + 2)) * X)) →
    (∀ k : ℕ, Z k * (C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2 - W k) =
      C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2) →
    (∀ k : ℕ, T k = 1 - Z k) →
    (1 + 2 * X) * PowerSeries.mk a = X ^ 2 * T 0 - (1 + X) * (1 + 2 * X) := by
  sorry

end OMA.S_oeis_a155456
