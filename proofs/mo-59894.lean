import OMAStatements.S_mo_59894
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_59894

lemma upper (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x : Fin 3 → ℝ, (A *ᵥ x) 0 ^ 2 + (A *ᵥ x) 1 ^ 2 + (A *ᵥ x) 2 ^ 2 ≤
      r ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) : ‖A‖ ≤ r := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  exact h _

lemma lower (A : Matrix (Fin 3) (Fin 3) ℝ) : |A 0 0| ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have h := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A).le_opNorm
    (EuclideanSpace.single 0 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp [Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 2 0)]

/-- Bessel: the corner entry of the projector of a Stiefel matrix is at most one. -/
lemma corner_le (Z : Matrix (Fin 3) (Fin 2) ℝ) (hZ : S_mo_59894.IsStiefel Z) :
    (Z * Z.transpose) 0 0 ≤ 1 := by
  have h00 := congrFun (congrFun hZ 0) 0
  have h01 := congrFun (congrFun hZ 0) 1
  have h11 := congrFun (congrFun hZ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h00 h01 h11 ⊢
  have key : (1 - Z 0 0 * Z 0 0 - Z 0 1 * Z 0 1) ^ 2 + (Z 0 0 * Z 1 0 + Z 0 1 * Z 1 1) ^ 2 +
      (Z 0 0 * Z 2 0 + Z 0 1 * Z 2 1) ^ 2 = 1 - (Z 0 0 * Z 0 0 + Z 0 1 * Z 0 1) := by
    linear_combination (Z 0 0 * Z 0 0) * h00 + (Z 0 1 * Z 0 1) * h11 +
      (2 * Z 0 0 * Z 0 1) * h01
  nlinarith [key, sq_nonneg (1 - Z 0 0 * Z 0 0 - Z 0 1 * Z 0 1),
    sq_nonneg (Z 0 0 * Z 1 0 + Z 0 1 * Z 1 1), sq_nonneg (Z 0 0 * Z 2 0 + Z 0 1 * Z 2 1)]

/-- The unperturbed point of the Stiefel manifold. -/
def X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- A small perturbation. -/
noncomputable def E : Matrix (Fin 3) (Fin 2) ℝ := !![1 / 5, 0; 0, 0; 0, 0]

/-- A second closest point with a different projector. -/
noncomputable def Y : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 12 / 13; 0, 5 / 13]

lemma X_stiefel : S_mo_59894.IsStiefel X := by
  unfold S_mo_59894.IsStiefel X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

lemma Y_stiefel : S_mo_59894.IsStiefel Y := by
  unfold S_mo_59894.IsStiefel Y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma lower_all (Z : Matrix (Fin 3) (Fin 2) ℝ) (hZ : S_mo_59894.IsStiefel Z) :
    11 / 25 ≤ S_mo_59894.projDist (X + E) Z := by
  unfold S_mo_59894.projDist
  refine le_trans ?_ (lower _)
  have hc := corner_le Z hZ
  have : ((X + E) * (X + E).transpose - Z * Z.transpose) 0 0 =
      36 / 25 - (Z * Z.transpose) 0 0 := by
    rw [Matrix.sub_apply]
    simp [X, E, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  rw [this, abs_of_nonneg (by linarith)]
  linarith

lemma upper_X : S_mo_59894.projDist (X + E) X ≤ 11 / 25 := by
  unfold S_mo_59894.projDist
  have hM : (X + E) * (X + E).transpose - X * X.transpose =
      !![11 / 25, 0, 0; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, E, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  rw [hM]
  refine upper _ _ (by norm_num) fun x => ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0)]

lemma upper_Y : S_mo_59894.projDist (X + E) Y ≤ 11 / 25 := by
  unfold S_mo_59894.projDist
  have hM : (X + E) * (X + E).transpose - Y * Y.transpose =
      !![11 / 25, 0, 0; 0, 25 / 169, -60 / 169; 0, -60 / 169, -25 / 169] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, E, Y, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three] <;>
      norm_num
  rw [hM]
  refine upper _ _ (by norm_num) fun x => ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0)]

end OMA.P_mo_59894

open OMA.P_mo_59894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59894.main) := by
  intro h
  have hXc : OMA.S_mo_59894.IsClosest (X + E) X :=
    ⟨X_stiefel, fun Z hZ => le_trans upper_X (lower_all Z hZ)⟩
  have hYc : OMA.S_mo_59894.IsClosest (X + E) Y :=
    ⟨Y_stiefel, fun Z hZ => le_trans upper_Y (lower_all Z hZ)⟩
  have heq := h 3 2 X E X_stiefel X Y hXc hYc
  have h22 := congrFun (congrFun heq 2) 2
  simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h22
