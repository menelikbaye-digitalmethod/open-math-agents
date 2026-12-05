/-
Problem ID: oeis-a255929
OEIS A255929: Expansion of exp( Sum_{n >= 1} A210672(n)*x^n/n ).
https://oeis.org/A255929

OEIS Conjecture (Peter Bala, entry author, Mar 11 2015):
- It appears that this sequence is integer valued.
- This sequence is the particular case m = 2 of the following general conjecture.
- Let m be an integer and consider the sequence u(n) defined by the recurrence
  u(n) = m*Sum_{k = 0..n-1} binomial(2*n,2*k)*u(k) with the initial condition u(0) = 1.
  Then the expansion of exp( Sum_{n >= 1} u(n)*x^n/n ) has integer coefficients.

Reading: the catalogue conjecture for this entry is the general conjecture above, so `main`
states it for every integer `m`. For `m = 2`, the sequence `u_2` is OEIS A210672
(1, 2, 26, 842, 50906, ...), and the coefficients of `exp(∑_{n ≥ 1} u_2(n) * x^n / n)` are
the terms of this entry (1, 2, 15, 308, 13399, 1019106, ...).
-/

import Mathlib

namespace OMA.S_oeis_a255929

/-- The integer sequence `u_m(n)` defined by `u_m(0) = 1` and
`u_m(n) = m * ∑_{k=0}^{n-1} binomial(2*n, 2*k) * u_m(k)` for `n ≥ 1`.
For `m = 2`, this is OEIS A210672. -/
def u255929 (m : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    m * ∑ k : Fin (n + 1),
      (Nat.choose (2 * (n + 1)) (2 * k.1) : ℤ) * u255929 m k.1

/-- The formal power series `∑_{n ≥ 1} (u_m(n) / n) * X^n ∈ ℚ⟦X⟧`. -/
noncomputable def logSeries255929 (m : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (u255929 m n : ℚ) / (n : ℚ)

/-- The formal power series `exp(∑_{n ≥ 1} u_m(n) * X^n / n) ∈ ℚ⟦X⟧`.
For `m = 2`, its coefficients are OEIS A255929. -/
noncomputable def expSeries255929 (m : ℤ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (logSeries255929 m)

/-- Peter Bala's general conjecture for OEIS A255929: for every integer `m`, every
coefficient of `exp(∑_{n ≥ 1} u_m(n) * X^n / n)` is an integer. -/
theorem main :
    ∀ (m : ℤ) (n : ℕ), ∃ z : ℤ, PowerSeries.coeff n (expSeries255929 m) = (z : ℚ) := by
  sorry

end OMA.S_oeis_a255929
