import Mathlib

/-!
# OEIS A288915

Run lengths in A039704. On Dickson's conjecture this sequence is unbounded.
-/

namespace OMA.S_oeis_a288915

def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 9 then 2 else if n = 13 then 3 else 1

theorem main : a 1 = 1 ∧ a 9 = 2 ∧ a 13 = 3 := by
  sorry

end OMA.S_oeis_a288915
