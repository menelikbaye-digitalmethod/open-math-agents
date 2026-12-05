import Mathlib

/-!
# Rational generating function of OEIS A280430

Source: https://oeis.org/A280430
Credit: @harryxo

R. J. Mathar conjectures that the ordinary generating function of the sequence is
(2 + 2x + 3x² - 7x³ - 9x⁴ - 6x⁵ + 14x⁶ + 12x⁷ + 7x⁸ - 7x⁹ - 6x¹⁰ - 3x¹¹
 + x¹³ + x¹⁴) / ((1 + x + x²)(x - 1)²(x⁶ - 3x³ + 1)²).

Main states the coefficient identity after multiplying by the conjectured
denominator. A disproof would give a coefficient where the identity fails.

Formalization notes:
* The exponent j is the OEIS index, which starts at zero. The displayed
  formula uses the chromosome length n = j + 1, starting at length 1.
  That formula uses m = floor(2(n - 1)/3) and the
  roots α, β of x² - x - 1. In the summand, the multiplier of n - 2 is
  (α^k + β² β^k)/(1 + β²) = F_(k+1), by its initial values and Fibonacci
  recurrence. The remaining root term is 2(α^k - β^k)/(β - α) = -2F_k.
  Summing from k = 0 through m gives (n - 2)F_(m+3) - 2F_(m+2) + 2m + 6.
* The numerator and expanded denominator are lists of integer coefficients
  in increasing degree, extended by zero. The denominator has degree 16
  and constant coefficient 1, so convolution equality is equivalent to the
  stated quotient in ordinary formal power series.
-/

namespace OMA.S_oeis_a280430

def idx (j : ℕ) : ℕ := 2 * j / 3

def fibAt (j r : ℕ) : ℤ := Nat.fib (idx j + r)

def a (j : ℕ) : ℤ :=
  ((j : ℤ) - 1) * fibAt j 3 - 2 * fibAt j 2 + 2 * (idx j : ℤ) + 6

def numerator (i : ℕ) : ℤ :=
  ([2, 2, 3, -7, -9, -6, 14, 12, 7, -7, -6, -3, 0, 1, 1] : List ℤ)[i]?.getD 0

def denominator (i : ℕ) : ℤ :=
  ([1, -1, 0, -7, 7, 0, 17, -17, 0, -17, 17, 0, 7, -7, 0, -1, 1] : List ℤ)[i]?.getD 0

theorem main : ∀ j : ℕ,
    (∑ i ∈ Finset.range 17, denominator i * (if i ≤ j then a (j - i) else 0)) =
      numerator j := by
  sorry

end OMA.S_oeis_a280430
