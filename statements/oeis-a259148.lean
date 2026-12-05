import Mathlib

/-!
# A259148: phi(exp(-Pi)) as a series in the pentagonal coefficients A010815

Source: https://oeis.org/A259148
Credit: @ivillar

Status: open conjecture (Simon Plouffe, Sep 09 2025), as listed in the entry.

A259148: decimal expansion of phi(exp(-Pi)), where phi(q) = Product_{n>=1} (1-q^n) is the Euler
modular function; 0.95491878998767410375...

A010815 (offset 0): from Euler's Pentagonal Theorem, the coefficient of q^n in
Product_{m>=1} (1 - q^m); data 1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, ...

Conjecture (Simon Plouffe, Sep 09 2025): the constant equals Sum_{k>=0} A010815(k) / exp(k*Pi).

Formalization: `A010815 k` is the coefficient of x^k in the formal power series
Product_{m=1..k} (1 - x^m) over ℤ; the factors with m > k do not change this coefficient. The
constant is the real infinite product Product_{n>=1} (1 - q^n) at q = exp(-Pi), written with
n + 1 for n >= 0. `main` states that the real series Sum_{k>=0} A010815(k)/exp(k*Pi) equals it.
-/

namespace OMA.S_oeis_a259148

/-- A010815(k): the coefficient of x^k in Product_{m >= 1} (1 - x^m). -/
noncomputable def A010815 (k : ℕ) : ℤ :=
  PowerSeries.coeff k (∏ m ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ m : PowerSeries ℤ))

/-- Plouffe's conjecture: phi(exp(-Pi)) = Sum_{k>=0} A010815(k)/exp(k*Pi). -/
theorem main :
    ∑' k : ℕ, (A010815 k : ℝ) / Real.exp ((k : ℝ) * Real.pi) =
      ∏' n : ℕ, (1 - Real.exp (-Real.pi) ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a259148
