/-
Problem ID: oeis-a255926
OEIS A255926: Expansion of exp( Sum_{n >= 1} A210676(n)*x^n/n ).
https://oeis.org/A255926

OEIS Conjecture (Peter Bala, Mar 12 2015):
- It appears that this sequence is integer valued.
- This sequence is the particular case m = -3 of the following general conjecture.
- Let m be an integer and consider the sequence u(n) defined by the recurrence
  u(n) = m*Sum_{k = 0..n-1} binomial(2*n,2*k)*u(k) with the initial condition u(0) = 1.
  Then the expansion of exp( Sum_{n >= 1} u(n)*x^n/n ) has integer coefficients.
-/

import Mathlib

namespace OMA.S_oeis_a255926

/-- The integer sequence `u_m(n)` defined by `u_m(0) = 1` and
`u_m(n) = m * ∑_{k=0}^{n-1} binomial(2*n, 2*k) * u_m(k)` for `n ≥ 1`.
For `m = -3`, this is OEIS A210676. -/
def u255926 (m : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    m * ∑ k : Fin (n + 1),
      (Nat.choose (2 * (n + 1)) (2 * k.1) : ℤ) * u255926 m k.1

/-- The formal power series `∑_{n ≥ 1} (u_m(n) / n) * X^n ∈ ℚ⟦X⟧`. -/
noncomputable def logSeries255926 (m : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (u255926 m n : ℚ) / (n : ℚ)

/-- The formal power series `exp(∑_{n ≥ 1} u_m(n) * X^n / n) ∈ ℚ⟦X⟧`.
For `m = -3`, its coefficients are OEIS A255926. -/
noncomputable def expSeries255926 (m : ℤ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (logSeries255926 m)

/-- Peter Bala's general conjecture for OEIS A255926: for every integer `m`, every
coefficient of `exp(∑_{n ≥ 1} u_m(n) * X^n / n)` is an integer. -/
theorem main :
    ∀ (m : ℤ) (n : ℕ), ∃ z : ℤ, PowerSeries.coeff n (expSeries255926 m) = (z : ℚ) := by
  sorry

end OMA.S_oeis_a255926
