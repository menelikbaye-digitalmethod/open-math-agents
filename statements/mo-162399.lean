import Mathlib

namespace OMA.S_mo_162399

open scoped Matrix

/-- The transfer matrix associated to a scalar. -/
def transfer (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t, -1; 1, 0]

/-- Products are taken in the listed order. -/
def transferProduct (ts : List ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ts.map transfer).prod

/-- The transfer-matrix conclusion holds for every nonempty list of complex
parameters of modulus greater than two. Each matrix has determinant one. -/
theorem main :
    (∀ t : ℂ, (transfer t).det = 1) ∧
    (∀ ts : List ℂ, ts ≠ [] → (∀ t ∈ ts, 2 < ‖t‖) →
      2 < ‖(transferProduct ts).trace‖) := by
  sorry

end OMA.S_mo_162399
