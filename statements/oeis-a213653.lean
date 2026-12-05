import Mathlib

/-!
# A213653: Least semiprime whose digital sum is n, or 0 if no such integer exists.

Source: https://oeis.org/A213653
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A213653 (Robert G. Wilson v, Jun 17 2012), first
conjecture (M. F. Hasler): I conjecture that all terms > 278, except for 10001, end in the digit
9.

Conventions:
* The sequence has offset 0 (data 0, 10, 10001, 21, 4, 14, 6, 25, 26, 9, 46, 38, ...).
* A semiprime is a number with exactly two prime factors counted with multiplicity
  (`ArithmeticFunction.cardFactors s = 2`); the digital sum is `(Nat.digits 10 s).sum`. a(n) is
  the least semiprime with digital sum n (or 0 if there is none, and 0 is not > 278); the
  conjecture is stated for every least such semiprime m (`IsLeast`). Ending in the digit 9 is m %
  10 = 9.
-/

namespace OMA.S_oeis_a213653

/-- The conjecture recorded in A213653. -/
theorem main : ∀ n m : ℕ,
    IsLeast {s : ℕ | ArithmeticFunction.cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m →
    278 < m → m ≠ 10001 → m % 10 = 9 := by
  sorry

end OMA.S_oeis_a213653
