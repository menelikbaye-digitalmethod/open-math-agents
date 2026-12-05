import Mathlib

namespace OMA.S_mo_218827

/-- A returning nearest-neighbor walk on the square lattice has even
length. In particular the set Aₙ in the question is empty for odd n, so
its ratio must be interpreted along admissible lengths. Self-avoidance is
not needed for this parity obstruction.

Source: https://mathoverflow.net/questions/218827
Formalization: The endpoint coordinate sum is zero, a consequence of
returning to the origin, and all steps are nearest-neighbor steps. -/
theorem main : ∀ steps : List (ℤ × ℤ),
    (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
    (steps.map (fun v => v.1+v.2)).sum = 0 →
    (steps.length : ℤ) % 2 = 0 := by
  sorry

end OMA.S_mo_218827