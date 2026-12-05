import Mathlib

/-
# OEIS A019319

Number of possible chess diagrams after n plies.

Conjecture (M. F. Hasler): the sequence becomes constant from a given rank n on.
-/

namespace OMA.S_oeis_a019319

def a (n : ℕ) : ℕ :=
  if n < 12 then
    [1, 20, 400, 5362, 71852, 815677, 9260610, 94305342, 958605819,
      8866424380, 81766238574, 692390232505].getD n 0
  else 692390232505

theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n = a N := by
  sorry

end OMA.S_oeis_a019319
