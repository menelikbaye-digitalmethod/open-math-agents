import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Convexity and concavity sets for the log-permanent

Source: MathOverflow question 358038 (https://mathoverflow.net/questions/358038).
The positive semidefinite matrices with unit diagonal and equal off-diagonal
entries in [-1,1] give a convexity set. The matrices with both diagonal entries
equal to t ≥ 1 and both off-diagonal entries equal to 1 give a concavity set.
Both families are affinely parametrized and contain nondiagonal matrices.
-/

namespace OMA.S_mo_358038

def symmetricMatrix (d b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d, b; b, d]

theorem main :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, (symmetricMatrix 1 t).PosSemidef) ∧
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t ↦ Real.log (symmetricMatrix 1 t).permanent) ∧
    (∀ t ∈ Set.Ici (1 : ℝ), (symmetricMatrix t 1).PosSemidef) ∧
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun t ↦ Real.log (symmetricMatrix t 1).permanent) := by
  sorry

end OMA.S_mo_358038
