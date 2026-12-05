/-
Problem ID: oeis-a255930
OEIS A255930: Expansion of exp( Sum_{n >= 1} A210674(n)*x^n/n ).
https://oeis.org/A255930

OEIS Conjecture (Peter Bala, entry author, Mar 11 2015):
- It appears that this sequence is integer valued.
- This sequence is the particular case m = 3 of the following general conjecture.
- Let m be an integer and consider the sequence u(n) defined by the recurrence
  u(n) = m*Sum_{k = 0..n-1} binomial(2*n,2*k)*u(k) with the initial condition u(0) = 1.
  Then the expansion of exp( Sum_{n >= 1} u(n)*x^n/n ) has integer coefficients.

Reading: the catalogue conjecture for this entry is the general conjecture above, so `main`
states it for every integer `m`. For `m = 3`, the sequence `u_3` is OEIS A210674
(1, 3, 57, 2703, 239277, ...), and the coefficients of `exp(∑_{n ≥ 1} u_3(n) * x^n / n)` are
the terms of this entry (1, 3, 33, 991, 63060, 7018860, ...).
-/

import Mathlib

namespace OMA.S_oeis_a255930

/-- The integer sequence `u_m(n)` defined by `u_m(0) = 1` and
`u_m(n) = m * ∑_{k=0}^{n-1} binomial(2*n, 2*k) * u_m(k)` for `n ≥ 1`.
For `m = 3`, this is OEIS A210674. -/
def u255930 (m : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    m * ∑ k : Fin (n + 1),
      (Nat.choose (2 * (n + 1)) (2 * k.1) : ℤ) * u255930 m k.1

/-- The formal power series `∑_{n ≥ 1} (u_m(n) / n) * X^n ∈ ℚ⟦X⟧`. -/
noncomputable def logSeries255930 (m : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (u255930 m n : ℚ) / (n : ℚ)

/-- The formal power series `exp(∑_{n ≥ 1} u_m(n) * X^n / n) ∈ ℚ⟦X⟧`.
For `m = 3`, its coefficients are OEIS A255930. -/
noncomputable def expSeries255930 (m : ℤ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (logSeries255930 m)

/-- Peter Bala's general conjecture for OEIS A255930: for every integer `m`, every
coefficient of `exp(∑_{n ≥ 1} u_m(n) * X^n / n)` is an integer. -/
theorem main :
    ∀ (m : ℤ) (n : ℕ), ∃ z : ℤ, PowerSeries.coeff n (expSeries255930 m) = (z : ℚ) := by
  sorry

end OMA.S_oeis_a255930
