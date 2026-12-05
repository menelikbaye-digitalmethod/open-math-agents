import OMAStatements.S_mo_512412
import Mathlib

/-!
Disproof for mo-512412. Take the four skew-symmetric `6 × 6` matrices
`F₀ = e₀₁ + e₄₅`, `F₁ = e₀₁ + e₁₂`, `F₂ = e₀₃ + e₁₅ + e₂₄`, `F₃ = e₀₅ + e₁₃`
(`eₐᵦ = Eₐᵦ - Eᵦₐ`). Solving the linear equations `Aᵀ Fᵢ + Fᵢ A = Σⱼ Bᵢⱼ Fⱼ` shows that only
scalar `A`, `B` satisfy them, while `A = diag(1,1,1,-1,-1,-1)`, `B = diag(1,1,-1,-1)` is a
non-scalar solution of `Aᵀ Fᵢ A = Σⱼ Bᵢⱼ Fⱼ`.
-/

namespace OMA.P_mo_512412

open OMA.S_mo_512412

def F : Fin 4 → Mat 6 := ![
  !![0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0],
  !![0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, -1, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 2000000 in
theorem lie (A : Mat 6) (B : Mat 4)
    (h : ∀ i, A.transpose * F i + F i * A = mix B F i) :
    ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4) := by
  have e001 : A 0 0 + A 1 1 - B 0 0 - B 0 1 = 0 := by
    have h' := congrFun (congrFun (h 0) 0) 1
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e002 : A 1 2 = 0 := by
    have h' := congrFun (congrFun (h 0) 0) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e003 : A 1 3 - B 0 2 = 0 := by
    have h' := congrFun (congrFun (h 0) 0) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e004 : A 1 4 - A 5 0 = 0 := by
    have h' := congrFun (congrFun (h 0) 0) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e005 : A 1 5 + A 4 0 - B 0 3 = 0 := by
    have h' := congrFun (congrFun (h 0) 0) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e012 : -A 0 2 - B 0 1 = 0 := by
    have h' := congrFun (congrFun (h 0) 1) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e013 : -A 0 3 - B 0 3 = 0 := by
    have h' := congrFun (congrFun (h 0) 1) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e014 : -A 0 4 - A 5 1 = 0 := by
    have h' := congrFun (congrFun (h 0) 1) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e015 : -A 0 5 + A 4 1 - B 0 2 = 0 := by
    have h' := congrFun (congrFun (h 0) 1) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e024 : -A 5 2 - B 0 2 = 0 := by
    have h' := congrFun (congrFun (h 0) 2) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e025 : A 4 2 = 0 := by
    have h' := congrFun (congrFun (h 0) 2) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e034 : -A 5 3 = 0 := by
    have h' := congrFun (congrFun (h 0) 3) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e035 : A 4 3 = 0 := by
    have h' := congrFun (congrFun (h 0) 3) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e045 : A 4 4 + A 5 5 - B 0 0 = 0 := by
    have h' := congrFun (congrFun (h 0) 4) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e101 : A 0 0 + A 1 1 - A 2 0 - B 1 0 - B 1 1 = 0 := by
    have h' := congrFun (congrFun (h 1) 0) 1
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e102 : A 1 0 + A 1 2 = 0 := by
    have h' := congrFun (congrFun (h 1) 0) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e103 : A 1 3 - B 1 2 = 0 := by
    have h' := congrFun (congrFun (h 1) 0) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e104 : A 1 4 = 0 := by
    have h' := congrFun (congrFun (h 1) 0) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e105 : A 1 5 - B 1 3 = 0 := by
    have h' := congrFun (congrFun (h 1) 0) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e112 : -A 0 2 + A 1 1 + A 2 2 - B 1 1 = 0 := by
    have h' := congrFun (congrFun (h 1) 1) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e113 : -A 0 3 + A 2 3 - B 1 3 = 0 := by
    have h' := congrFun (congrFun (h 1) 1) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e114 : -A 0 4 + A 2 4 = 0 := by
    have h' := congrFun (congrFun (h 1) 1) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e115 : -A 0 5 + A 2 5 - B 1 2 = 0 := by
    have h' := congrFun (congrFun (h 1) 1) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e123 : -A 1 3 = 0 := by
    have h' := congrFun (congrFun (h 1) 2) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e125 : -A 1 5 = 0 := by
    have h' := congrFun (congrFun (h 1) 2) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e145 : -B 1 0 = 0 := by
    have h' := congrFun (congrFun (h 1) 4) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e201 : A 3 1 - A 5 0 - B 2 0 - B 2 1 = 0 := by
    have h' := congrFun (congrFun (h 2) 0) 1
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e202 : A 3 2 - A 4 0 = 0 := by
    have h' := congrFun (congrFun (h 2) 0) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e203 : A 0 0 + A 3 3 - B 2 2 = 0 := by
    have h' := congrFun (congrFun (h 2) 0) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e204 : A 2 0 + A 3 4 = 0 := by
    have h' := congrFun (congrFun (h 2) 0) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e205 : A 1 0 + A 3 5 - B 2 3 = 0 := by
    have h' := congrFun (congrFun (h 2) 0) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e212 : -A 4 1 + A 5 2 - B 2 1 = 0 := by
    have h' := congrFun (congrFun (h 2) 1) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e213 : A 0 1 + A 5 3 - B 2 3 = 0 := by
    have h' := congrFun (congrFun (h 2) 1) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e214 : A 2 1 + A 5 4 = 0 := by
    have h' := congrFun (congrFun (h 2) 1) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e215 : A 1 1 + A 5 5 - B 2 2 = 0 := by
    have h' := congrFun (congrFun (h 2) 1) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e223 : A 0 2 + A 4 3 = 0 := by
    have h' := congrFun (congrFun (h 2) 2) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e224 : A 2 2 + A 4 4 - B 2 2 = 0 := by
    have h' := congrFun (congrFun (h 2) 2) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e225 : A 1 2 + A 4 5 = 0 := by
    have h' := congrFun (congrFun (h 2) 2) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e234 : -A 0 4 + A 2 3 = 0 := by
    have h' := congrFun (congrFun (h 2) 3) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e235 : -A 0 5 + A 1 3 = 0 := by
    have h' := congrFun (congrFun (h 2) 3) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e245 : A 1 4 - A 2 5 - B 2 0 = 0 := by
    have h' := congrFun (congrFun (h 2) 4) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e301 : -A 3 0 + A 5 1 - B 3 0 - B 3 1 = 0 := by
    have h' := congrFun (congrFun (h 3) 0) 1
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e303 : A 1 0 + A 5 3 - B 3 2 = 0 := by
    have h' := congrFun (congrFun (h 3) 0) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e304 : A 5 4 = 0 := by
    have h' := congrFun (congrFun (h 3) 0) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e305 : A 0 0 + A 5 5 - B 3 3 = 0 := by
    have h' := congrFun (congrFun (h 3) 0) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e312 : A 3 2 - B 3 1 = 0 := by
    have h' := congrFun (congrFun (h 3) 1) 2
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e313 : A 1 1 + A 3 3 - B 3 3 = 0 := by
    have h' := congrFun (congrFun (h 3) 1) 3
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e314 : A 3 4 = 0 := by
    have h' := congrFun (congrFun (h 3) 1) 4
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e315 : A 0 1 + A 3 5 - B 3 2 = 0 := by
    have h' := congrFun (congrFun (h 3) 1) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e335 : A 0 3 - A 1 5 = 0 := by
    have h' := congrFun (congrFun (h 3) 3) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have e345 : A 0 4 - B 3 0 = 0 := by
    have h' := congrFun (congrFun (h 3) 4) 5
    simp [F, mix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h'
    first | linear_combination h' | linear_combination -h'
  have hA01 : A 0 1 = 0 := by linear_combination (-1) * e002 + e102 + (-1/2) * e205 + (1/2) * e213 + (-1/2) * e303 + (1/2) * e315
  have hA02 : A 0 2 = 0 := by linear_combination (-1) * e035 + e223
  have hA03 : A 0 3 = 0 := by linear_combination (-1) * e125 + e335
  have hA04 : A 0 4 = 0 := by linear_combination (-1) * e105 + e113 + (-2) * e125 + (-1) * e234 + e335
  have hA05 : A 0 5 = 0 := by linear_combination (-1) * e123 + (-1) * e235
  have hA10 : A 1 0 = 0 := by linear_combination (-1) * e002 + e102
  have hA11 : A 1 1 = A 0 0 := by linear_combination (-1/2) * e203 + (1/2) * e215 + (-1/2) * e305 + (1/2) * e313
  have hA12 : A 1 2 = 0 := by linear_combination e002
  have hA13 : A 1 3 = 0 := by linear_combination (-1) * e123
  have hA14 : A 1 4 = 0 := by linear_combination e104
  have hA15 : A 1 5 = 0 := by linear_combination (-1) * e125
  have hA20 : A 2 0 = 0 := by linear_combination e204 + (-1) * e314
  have hA21 : A 2 1 = 0 := by linear_combination e214 + (-1) * e304
  have hA22 : A 2 2 = A 0 0 := by linear_combination (-1) * e035 + (-1) * e101 + e112 + e145 + (-1) * e204 + e223 + e314
  have hA23 : A 2 3 = 0 := by linear_combination (-1) * e105 + e113 + (-2) * e125 + e335
  have hA24 : A 2 4 = 0 := by linear_combination (-1) * e105 + e113 + e114 + (-2) * e125 + (-1) * e234 + e335
  have hA25 : A 2 5 = 0 := by linear_combination (-1) * e103 + e115 + (-2) * e123 + (-1) * e235
  have hA30 : A 3 0 = 0 := by linear_combination (-1) * e005 + e013 + (-1) * e014 + (2) * e105 + (-2) * e113 + (2) * e125 + (-1) * e202 + (2) * e234 + (-1) * e301 + e312 + (-1) * e335 + e345
  have hA31 : A 3 1 = 0 := by linear_combination (2) * e003 + (-1) * e004 + (-1) * e015 + (-1) * e024 + e103 + (2) * e104 + (-1) * e115 + (5) * e123 + e201 + (-1) * e212 + (2) * e235 + (-1) * e245
  have hA32 : A 3 2 = 0 := by linear_combination e005 + (-1) * e013 + (2) * e125 + e202 + (-1) * e335
  have hA33 : A 3 3 = A 0 0 := by linear_combination (-1/2) * e001 + (1/2) * e012 + (-1) * e035 + (1/2) * e045 + (-1/2) * e101 + (1/2) * e112 + (1/2) * e145 + (1/2) * e203 + (-1/2) * e204 + e223 + (-1/2) * e224 + (-1/2) * e305 + (1/2) * e313 + (1/2) * e314
  have hA34 : A 3 4 = 0 := by linear_combination e314
  have hA35 : A 3 5 = 0 := by linear_combination (-1) * e034 + (1/2) * e205 + (-1/2) * e213 + (-1/2) * e303 + (1/2) * e315
  have hA40 : A 4 0 = 0 := by linear_combination e005 + (-1) * e013 + (2) * e125 + (-1) * e335
  have hA41 : A 4 1 = 0 := by linear_combination (-1) * e003 + e015 + (-2) * e123 + (-1) * e235
  have hA42 : A 4 2 = 0 := by linear_combination e025
  have hA43 : A 4 3 = 0 := by linear_combination e035
  have hA44 : A 4 4 = A 0 0 := by linear_combination (-1/2) * e001 + (1/2) * e012 + (1/2) * e045 + (1/2) * e101 + (-1/2) * e112 + (-1/2) * e145 + (-1/2) * e203 + (1/2) * e204 + (1/2) * e224 + (-1/2) * e305 + (1/2) * e313 + (-1/2) * e314
  have hA45 : A 4 5 = 0 := by linear_combination (-1) * e002 + e225
  have hA50 : A 5 0 = 0 := by linear_combination (-1) * e004 + e104
  have hA51 : A 5 1 = 0 := by linear_combination (-1) * e014 + e105 + (-1) * e113 + (2) * e125 + e234 + (-1) * e335
  have hA52 : A 5 2 = 0 := by linear_combination e003 + (-1) * e024 + e123
  have hA53 : A 5 3 = 0 := by linear_combination (-1) * e034
  have hA54 : A 5 4 = 0 := by linear_combination e304
  have hA55 : A 5 5 = A 0 0 := by linear_combination (-1/2) * e001 + (1/2) * e012 + (-1) * e035 + (1/2) * e045 + (-1/2) * e101 + (1/2) * e112 + (1/2) * e145 + (-1/2) * e204 + (1/2) * e215 + e223 + (-1/2) * e224 + (1/2) * e314
  have hB01 : B 0 1 = 0 := by linear_combination (-1) * e012 + e035 + (-1) * e223
  have hB02 : B 0 2 = 0 := by linear_combination (-1) * e003 + (-1) * e123
  have hB03 : B 0 3 = 0 := by linear_combination (-1) * e013 + e125 + (-1) * e335
  have hB10 : B 1 0 = 0 := by linear_combination (-1) * e145
  have hB11 : B 1 1 = B 0 0 := by linear_combination e001 + (-1) * e012 + e035 + (-1) * e101 + e145 + (-1) * e204 + (-1) * e223 + e314
  have hB12 : B 1 2 = 0 := by linear_combination (-1) * e103 + (-1) * e123
  have hB13 : B 1 3 = 0 := by linear_combination (-1) * e105 + (-1) * e125
  have hB20 : B 2 0 = 0 := by linear_combination e103 + e104 + (-1) * e115 + (2) * e123 + e235 + (-1) * e245
  have hB21 : B 2 1 = 0 := by linear_combination (2) * e003 + (-1) * e015 + (-1) * e024 + (3) * e123 + (-1) * e212 + e235
  have hB22 : B 2 2 = B 0 0 := by linear_combination (1/2) * e001 + (-1/2) * e012 + (1/2) * e045 + (-1/2) * e101 + (1/2) * e112 + (1/2) * e145 + (-1/2) * e204 + (-1/2) * e215 + (-1/2) * e224 + (1/2) * e314
  have hB23 : B 2 3 = 0 := by linear_combination (-1) * e002 + (-1) * e034 + e102 + (-1/2) * e205 + (-1/2) * e213 + (-1/2) * e303 + (1/2) * e315
  have hB30 : B 3 0 = 0 := by linear_combination (-1) * e105 + e113 + (-2) * e125 + (-1) * e234 + e335 + (-1) * e345
  have hB31 : B 3 1 = 0 := by linear_combination e005 + (-1) * e013 + (2) * e125 + e202 + (-1) * e312 + (-1) * e335
  have hB32 : B 3 2 = 0 := by linear_combination (-1) * e002 + (-1) * e034 + e102 + (-1) * e303
  have hB33 : B 3 3 = B 0 0 := by linear_combination (1/2) * e001 + (-1/2) * e012 + (1/2) * e045 + (-1/2) * e101 + (1/2) * e112 + (1/2) * e145 + (1/2) * e203 + (-1/2) * e204 + (-1/2) * e224 + (-1/2) * e305 + (-1/2) * e313 + (1/2) * e314
  refine ⟨A 0 0, B 0 0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hA01, hA02, hA03, hA04, hA05, hA10, hA11, hA12, hA13, hA14, hA15, hA20, hA21, hA22, hA23, hA24, hA25, hA30, hA31, hA32, hA33, hA34, hA35, hA40, hA41, hA42, hA43, hA44, hA45, hA50, hA51, hA52, hA53, hA54, hA55]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hB01, hB02, hB03, hB10, hB11, hB12, hB13, hB20, hB21, hB22, hB23, hB30, hB31, hB32, hB33]

end OMA.P_mo_512412

open OMA.S_mo_512412 OMA.P_mo_512412 in
theorem OMA.solution : type_of% @OMA.S_mo_512412.main := by
  intro H
  have hF0 : F ≠ 0 := by
    intro h
    have := congrFun (congrFun (congrFun h 0) 0) 1
    simp [F] at this
  have hskew : ∀ i, (F i).transpose = -(F i) := by
    intro i
    ext r c
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [F]
  set A0 : Mat 6 := Matrix.diagonal ![1, 1, 1, -1, -1, -1] with hA0
  set B0 : Mat 4 := Matrix.diagonal ![1, 1, -1, -1] with hB0
  have hdA : A0.det ≠ 0 := by
    simp [hA0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hdB : B0.det ≠ 0 := by
    simp [hB0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hg : ∀ i, A0.transpose * F i * A0 = mix B0 F i := by
    intro i
    ext r c
    simp only [mix, hA0, hB0, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [F]
  obtain ⟨a, b, hA, -⟩ := H F hF0 hskew lie A0 B0 hdA hdB hg
  have h1 := congrFun (congrFun hA 0) 0
  have h2 := congrFun (congrFun hA 3) 3
  simp [hA0] at h1 h2
  rw [← h1] at h2
  norm_num at h2
