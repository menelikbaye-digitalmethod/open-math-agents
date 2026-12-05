import Mathlib

/-!
# A124689: Position of the first n in the decimal expansion of e^n, or -1 if the digits of n never appear.

Source: https://oeis.org/A124689
Credit: @jsnider3

Formalizes the conjecture recorded in A124689: -1 only occurs in the first entry of the sequence
(the entry is a(0) = -1, since e^0 = 1 has no digit 0). That is, for every n >= 1 the decimal
digits of n appear as a block of consecutive digits in the decimal expansion of e^n.

Conventions:
* The decimal expansion of a positive real x is read from its first (leading) digit, through the
  integer part and then the fractional part, as in the entry: a(1) = 3 because e = 2.71828...
  has the digit 1 in position 3. (The listed positions a(1), ..., a(22) were checked with a separate
  program from 2000-digit values of e^n.)
* With L the number of decimal digits of n >= 1, the block of L consecutive digits of x ending at
  the k-th place after the decimal point (k an integer; k <= 0 means a place in the integer part) is
  the number floor(x * 10^k) mod 10^L. Since the leading digit of n is nonzero, this block equals n
  exactly when n occurs in the decimal expansion of x at that place (no leading zeros are created).
-/

namespace OMA.S_oeis_a124689

/-- The decimal digits of `n` appear as a block in the decimal expansion of `x > 0`. -/
def DigitsAppear (n : ℕ) (x : ℝ) : Prop :=
  ∃ k : ℤ, Int.floor (x * (10 : ℝ) ^ k) % (10 : ℤ) ^ (Nat.digits 10 n).length = n

/-- The conjecture recorded in A124689: for every n >= 1 the digits of n appear in e^n. -/
theorem main : ∀ n : ℕ, 1 ≤ n → DigitsAppear n (Real.exp n) := by
  sorry

end OMA.S_oeis_a124689
