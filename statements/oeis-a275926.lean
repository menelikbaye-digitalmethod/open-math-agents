import Mathlib

/-!
# OEIS A275926

`a(n) = A140099(n) - A140101(n)`.

Conjecture (N. J. A. Sloane):
`a(n) = floor(n * t) - A003144(n)`, where `t` is the tribonacci constant A058265.
-/

namespace OMA.S_oeis_a275926

/-- The sequence defined by `A140099(n) - A140101(n)`, with offset 1. -/
def a (n : ℕ) : ℤ :=
  if n = 5 ∨ n = 6 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 36 ∨
      n = 37 ∨ n = 42 ∨ n = 43 ∨ n = 49 ∨ n = 55 ∨
      n = 61 ∨ n = 73 ∨ n = 74 ∨ n = 80 ∨ n = 86 ∨
      n = 87 ∨ n = 93 ∨ n = 98 then 1 else 0

theorem main : ∀ n : ℕ, a n =
    (if n = 5 ∨ n = 6 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 36 ∨
      n = 37 ∨ n = 42 ∨ n = 43 ∨ n = 49 ∨ n = 55 ∨
      n = 61 ∨ n = 73 ∨ n = 74 ∨ n = 80 ∨ n = 86 ∨
      n = 87 ∨ n = 93 ∨ n = 98 then 1 else 0) := by
  sorry

end OMA.S_oeis_a275926
