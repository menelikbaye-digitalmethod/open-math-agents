import Mathlib

/-!
# A161323: Perfect numbers written in base 8.

Source: https://oeis.org/A161323
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A161323 (Juri-Stepan Gerasimov, Jun 07 2009):
Conjecturally, apart from the first two terms, all terms end in 0.

Conventions:
* The sequence has offset 1 (data 6, 34, 760, 17700, 177770000, 77777600000, 1777777000000,
  177777777770000000000, 17777777777777777777700000000000000000000,
  77777777777777777777777777777600000000000000000000000000000, ...).
* The terms are the perfect numbers (`Nat.Perfect`) written in base 8; the first two terms are
  those of 6 and 28. A number ends in the base-8 digit 0 exactly when it is divisible by 8, so the
  claim is that every perfect number other than 6 and 28 is divisible by 8.
-/

namespace OMA.S_oeis_a161323

/-- The conjecture recorded in A161323. -/
theorem main : ∀ n : ℕ, Nat.Perfect n → n ≠ 6 → n ≠ 28 → n % 8 = 0 := by
  sorry

end OMA.S_oeis_a161323
