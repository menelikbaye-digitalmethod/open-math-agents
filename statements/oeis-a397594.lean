import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A397594: parity of the coefficients of a generating function

Source: https://oeis.org/A397594
Credit: @gblacher2

For every positive integer `m`, the sum of the first `m` coefficients of
`A(X / m)^m` is `4^(m-1)`, where `A(X) = ∑ a(j) X^j`.
The coefficients in the entry are indexed from zero.
-/

namespace OMA.S_oeis_a397594

/-- The coefficient of degree `j` of `A(X / m)` is `a(j) / m^j`. -/
def scaledSeries (a : ℕ → ℤ) (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => (a j : ℚ) / (m : ℚ) ^ j

/-- For indices above three, the odd terms are exactly those at distance one
from a power of two with exponent greater than one. -/
theorem main :
    ∀ (a : ℕ → ℤ),
      (∀ m : ℕ, 0 < m →
        (∑ j ∈ Finset.range m, PowerSeries.coeff j (scaledSeries a m ^ m)) =
          (4 : ℚ) ^ (m - 1)) →
      ∀ n : ℕ, 3 < n → (Odd (a n) ↔
        ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1)) := by
  sorry

end OMA.S_oeis_a397594
