import Mathlib

/-!
# OEIS A317800: parity of the coefficients of A(x) with A(-A(-x)) = x

Source: https://oeis.org/A317800
Credit: Sudharsan Rajendiran

A317800 is defined by: the g.f. `A(x) = x + x^2 + x^3 + 4 x^4 + ...` satisfies
`Sum_{n>=1} (A(x) - (-1)^n A(-x))^n (-1)^n / n = 0`. The entry (Paul D. Hanna, Aug 2018)
conjectures: odd terms occur at `a(2^k - 1)` and `a(2^k - 2)` for `k > 1` and at `a(1)`, while
`a(n)` is even elsewhere.

Conventions: offset 1, `a(n)` is the coefficient of `x^n` in `A`. Write `C` and `S` for the
even and odd parts of `A`. The defining sum equals `-arctanh(2C) - log(1 - 4 S^2)/2`, so the
definition is equivalent to `(1 - 4 S^2)(1 + 2C) = 1 - 2C`, i.e. `C = S^2 (1 + 2C)` (formula (5a)
of the entry, `S^2 = C/(1 + 2C)`). This relation alone does not pin down the odd part, so we also
impose the entry's formula (1) `A(-A(-x)) = x`, used by its PARI program; note `-A(-x) = S - C`.
Together with `A(0) = 0` and `a(1) = 1` these determine `A` uniquely (coefficient by coefficient),
and reproduce the data. The claim is stated for every power series over ℚ with these properties.
-/

namespace OMA.S_oeis_a317800

/-- The even part `C = (A(x) + A(-x))/2`. -/
noncomputable def evenPart (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then PowerSeries.coeff n A else 0

/-- The odd part `S = (A(x) - A(-x))/2`. -/
noncomputable def oddPart (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 0 else PowerSeries.coeff n A

/-- `A` is the g.f. of A317800: `A(0) = 0`, `a(1) = 1`, `C = S^2 (1 + 2C)` and `A(-A(-x)) = x`. -/
def IsSol (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
  evenPart A = oddPart A ^ 2 * (1 + 2 * evenPart A) ∧
  PowerSeries.subst (oddPart A - evenPart A) A = PowerSeries.X

/-- The conjectured positions of odd terms: `n = 1`, or `n = 2^k - 1` or `n = 2^k - 2` with `k > 1`. -/
def OddPos (n : ℕ) : Prop := n = 1 ∨ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k - 2)

open Classical in
theorem main :
    ∀ A : PowerSeries ℚ, IsSol A → ∀ n : ℕ, 1 ≤ n →
      ∃ z : ℤ, PowerSeries.coeff n A = 2 * z + (if OddPos n then 1 else 0) := by
  sorry

end OMA.S_oeis_a317800
