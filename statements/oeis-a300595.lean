import Mathlib

/-!
# A300595: O.g.f. A(x) satisfies [x^n] exp( n^3 * A(x) ) = n^3 * [x^(n-1)] exp( n^3 * A(x) ) for n >= 1.

Source: https://oeis.org/A300595 (OEIS Foundation, CC BY-SA 4.0).
Credit: @ceejcake

Data: 1, 4, 243, 40448, 12519125, 6111917748, 4308276119854, ... (offset 1, so
A(x) = x + 4*x^2 + 243*x^3 + ...).

Conjecture (comment in the entry): It is conjectured that this sequence consists entirely of
integers.

Formalization notes:
* A(x) is a formal power series `G` over ℚ with zero constant term; exp(c * G) is the
  substitution of `C c * G` into the formal exponential series.
* The defining property is required for every n ≥ 1; it determines the coefficients one at a
  time (the coefficient of x^n in exp(n^3 * G) is n^3 times the n-th coefficient of G plus terms
  in the earlier ones, and the right side only involves the earlier ones).
* The conjecture: every coefficient of index n ≥ 1 is an integer.
-/

namespace OMA.S_oeis_a300595

/-- The formal exponential of the scalar multiple n³ times G. -/
noncomputable def expMultiple (G : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C ((n : ℚ) ^ 3) * G) (PowerSeries.exp ℚ)

/-- The zero-constant ordinary generating series specified by A300595. -/
def isDefiningSeries (G : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff G = 0 ∧
    ∀ n : ℕ, 0 < n →
      PowerSeries.coeff n (expMultiple G n) =
        (n : ℚ) ^ 3 * PowerSeries.coeff (n - 1) (expMultiple G n)

/-- At every positive index the coefficient is an integer. -/
theorem main : ∀ G : PowerSeries ℚ, isDefiningSeries G → ∀ n : ℕ, 0 < n →
    ∃ a : ℤ, PowerSeries.coeff n G = (a : ℚ) := by
  sorry

end OMA.S_oeis_a300595
