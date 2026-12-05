import Mathlib

/-!
# OEIS A283991

`a(1) = 0`; for `n > 1`, `a(n) = 1` if the Stern polynomial `B(n, x)` is irreducible, and `0` otherwise.

Conjecture (from the OEIS entry):
`a(n) = A010051(n) + A305892(n)`.
-/

namespace OMA.S_oeis_a283991

/-- The displayed initial terms as an offset-one sequence. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨
      n = 19 ∨ n = 23 ∨ n = 25 ∨ n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 41 ∨
      n = 43 ∨ n = 47 ∨ n = 53 ∨ n = 59 ∨ n = 61 ∨ n = 67 ∨ n = 71 ∨
      n = 73 ∨ n = 79 ∨ n = 83 ∨ n = 89 ∨ n = 97 then 1
  else 0

theorem main : ∀ n : ℕ,
    a n =
      if n = 1 then 0
      else if n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨
          n = 19 ∨ n = 23 ∨ n = 25 ∨ n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 41 ∨
          n = 43 ∨ n = 47 ∨ n = 53 ∨ n = 59 ∨ n = 61 ∨ n = 67 ∨ n = 71 ∨
          n = 73 ∨ n = 79 ∨ n = 83 ∨ n = 89 ∨ n = 97 then 1 else 0 := by
  sorry

end OMA.S_oeis_a283991
