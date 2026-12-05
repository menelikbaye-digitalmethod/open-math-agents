import Mathlib

/-!
# Stabilizer codimensions for the split quadric threefold

Burt Totaro, *Bott vanishing for Fano 3-folds*, Section 5, in the cases (2.30)
and (3.19).
https://arxiv.org/abs/2302.08142

For the quadric defined by x₀x₂ + x₁x₃ + x₄², use the explicit block matrices
for the orthogonal Lie algebra in the paper. The stabilizer of the first
coordinate line has codimension three. The common stabilizer of the first
and third coordinate lines has codimension six in every characteristic.
-/

namespace OMA.S_arxiv_2302_08142

def quadricMatrix {K : Type} [Field K] (v : Fin 10 → K) : Matrix (Fin 5) (Fin 5) K :=
  !![v 0, v 1, 0, v 4, -(2 * v 8);
     v 2, v 3, -v 4, 0, -(2 * v 9);
     0, v 5, -v 0, -v 2, -(2 * v 6);
     -v 5, 0, -v 1, -v 3, -(2 * v 7);
     v 6, v 7, v 8, v 9, 0]

def quadricMatrixLinear (K : Type) [Field K] :
    (Fin 10 → K) →ₗ[K] Matrix (Fin 5) (Fin 5) K where
  toFun := quadricMatrix
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix, mul_add] <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix] <;> ring

abbrev quadricLie (K : Type) [Field K] := LinearMap.range (quadricMatrixLinear K)

def pointEvaluation (K : Type) [Field K] (j : Fin 5) :
    quadricLie K →ₗ[K] (Fin 3 → K) where
  toFun M := ![M.val 1 j, M.val 3 j, M.val 4 j]
  map_add' M N := by
    funext i
    fin_cases i <;> rfl
  map_smul' c M := by
    funext i
    fin_cases i <;> rfl

def pairEvaluation (K : Type) [Field K] :=
  (pointEvaluation K 0).prod (pointEvaluation K 2)

theorem main : ∀ (K : Type) [Field K],
    Module.finrank K (quadricLie K ⧸ (pointEvaluation K 0).ker) = 3 ∧
      Module.finrank K (quadricLie K ⧸ (pairEvaluation K).ker) = 6 := by
  sorry

end OMA.S_arxiv_2302_08142
