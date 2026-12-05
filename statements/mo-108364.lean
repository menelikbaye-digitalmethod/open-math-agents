import Mathlib

namespace OMA.S_mo_108364

/-- Every nearest-neighbor walk on the square lattice has endpoint parity
x+y congruent to its length modulo 2. Hence the self-avoiding path count
in the question is zero whenever these parities differ. This is a parity
obstruction, not an asymptotic count.

Source: https://mathoverflow.net/questions/108364
Formalization: The steps of an arbitrary walk are listed explicitly, and
the sum of their coordinate sums is the endpoint coordinate sum. -/
theorem main : ∀ steps : List (ℤ × ℤ),
    (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
    (steps.map (fun v => v.1+v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
  sorry

end OMA.S_mo_108364