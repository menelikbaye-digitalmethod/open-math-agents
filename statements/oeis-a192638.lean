import Mathlib

/-!
# A192638: Numbers n such that 4n + 3 and 16n + 15 are prime

Source: https://oeis.org/A192638

Infinite under Dickson's conjecture.
-/

namespace OMA.S_oeis_a192638

theorem main : {n : ℕ | (4 * n + 3).Prime ∧ (16 * n + 15).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a192638
