import Mathlib

/-! Source: https://mathoverflow.net/questions/472517 -/

namespace OMA.S_mo_472517

/-- The positive roots of the irreducible A₃ system, in simple-root
coordinates, are the indicators of nonempty intervals of the Dynkin path. -/
def roots : Finset (Fin 3 → ℕ) :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]}

def count (strict : Bool) (m : ℕ) : ℕ :=
  (roots.filter fun r =>
    (if strict then r 1 = 1 ∧ r ≠ ![0, 1, 0] else r 1 = 1) ∧
    (r 0 + r 1 + r 2 = m)).card

/-- The proposed reflection of heights fails in A₃ with the middle simple
root and height two. The Coxeter number is four. The counts disagree for
either the strict or the weak interpretation of “bigger”. -/
theorem main : ∀ strict : Bool, count strict 2 ≠ count strict (4 - 2 - 1) := by sorry

end OMA.S_mo_472517
