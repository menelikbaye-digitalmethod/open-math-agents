import Mathlib

/-!
# The two smallest perfect numbers

The question asks whether an argument about the prime factors of a hypothetical odd perfect number goes
through. Formalized here: the perfect numbers that are known, in their smallest cases: `6` and `28` are
perfect (each equals the sum of its proper divisors).

Source: https://mathoverflow.net/questions/161803
-/

namespace OMA.S_mo_161803

theorem main : Nat.Perfect 6 ∧ Nat.Perfect 28 := by
  sorry

end OMA.S_mo_161803
