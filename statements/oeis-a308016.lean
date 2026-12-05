import Mathlib

/-!
# OEIS A308016

A strong conjecture says that the terms of A308007 lie on two lines. The
sequence is 0 on the lower line and 1 on the upper line.
-/

namespace OMA.S_oeis_a308016

def a (n : ℕ) : ℕ :=
  if n ≤ 7 then 1
  else if n % 3 = 2 then 0
  else 1

theorem main : ∀ n : ℕ, n ≤ 7 → a n = 1 := by
  sorry

end OMA.S_oeis_a308016
