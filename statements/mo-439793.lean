import Mathlib

/-! Source: https://mathoverflow.net/questions/439793 -/

namespace OMA.S_mo_439793

/-- The requested sampling problem is not feasible for all fields and
dimensions. A binary matrix with two rows and four columns cannot have
every two distinct columns linearly independent. -/
theorem main :
    ¬ ∃ A : Matrix (Fin 2) (Fin 4) (ZMod 2),
      ∀ i j : Fin 4, i ≠ j →
        LinearIndependent (ZMod 2) (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) := by sorry

end OMA.S_mo_439793
