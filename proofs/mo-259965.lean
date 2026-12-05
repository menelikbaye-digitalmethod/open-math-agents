import OMAStatements.S_mo_259965
import Mathlib

open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem OMA.opnorm_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [ofLp_toEuclideanCLM, mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  intro n N _
  simp only
  have hNT : ‖Nᵀ‖ = ‖N‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose N
  have hsplit : N = (1 / 2 : ℝ) • (N + Nᵀ) + (1 / 2 : ℝ) • (N - Nᵀ) := by
    rw [← smul_add]; ext i j; simp; ring
  have hT : ‖(1 / 2 : ℝ) • (N - Nᵀ)‖ ≤ Real.sqrt (-(((1 / 2 : ℝ) • (N - Nᵀ)) * ((1 / 2 : ℝ) • (N - Nᵀ))).trace) := by
    refine (OMA.opnorm_le_frob _).trans (le_of_eq (congrArg Real.sqrt ?_))
    simp only [trace, diag, mul_apply, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · calc ‖(1 / 2 : ℝ) • (N + Nᵀ)‖ ≤ ‖(1 / 2 : ℝ)‖ * ‖N + Nᵀ‖ := norm_smul_le _ _
      _ ≤ ‖(1 / 2 : ℝ)‖ * (‖N‖ + ‖Nᵀ‖) := by gcongr; exact norm_add_le _ _
      _ = ‖N‖ := by rw [hNT]; norm_num; ring
  · calc ‖N‖ = ‖(1 / 2 : ℝ) • (N + Nᵀ) + (1 / 2 : ℝ) • (N - Nᵀ)‖ := by rw [← hsplit]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by gcongr
