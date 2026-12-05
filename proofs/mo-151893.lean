import OMAStatements.S_mo_151893
import Mathlib

namespace OMA.P_mo_151893

open Matrix OMA.S_mo_151893
open scoped Matrix

private def quaternionMatrix (a b : ℝ) : RealMatrix 4 :=
  !![a, -b, -b, -b;
     b, a, -b, b;
     b, b, a, -b;
     b, -b, b, a]

private theorem quaternion_orthogonality (a b : ℝ) :
    quaternionMatrix a b * (quaternionMatrix a b)ᵀ =
      diagonal (fun _ : Fin 4 => a ^ 2 + 3 * b ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem quaternion_entry_sum (a b : ℝ) :
    (∑ i, ∑ j, |quaternionMatrix a b i j|) = 4 * (|a| + 3 * |b|) := by
  simp [quaternionMatrix, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private noncomputable def firstParam (t : ℝ) : ℝ := 1 / 2 - t

private noncomputable def otherParam (t : ℝ) : ℝ :=
  Real.sqrt ((1 - firstParam t ^ 2) / 3)

private noncomputable def curve (t : ℝ) : RealMatrix 4 :=
  quaternionMatrix (firstParam t) (otherParam t)

private theorem curve_continuous : Continuous curve := by
  have ha : Continuous firstParam := by unfold firstParam; fun_prop
  have hb : Continuous otherParam := by unfold otherParam; fun_prop
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact ha | exact hb | exact hb.neg

private theorem first_bounded {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |firstParam t| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := ht
  unfold firstParam
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem argument_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 : ℝ) / 4 ≤ (1 - firstParam t ^ 2) / 3 := by
  have h := (sq_le_sq₀ (abs_nonneg (firstParam t)) (by norm_num)).mpr (first_bounded ht)
  rw [sq_abs] at h
  linarith

private theorem unit_params {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    firstParam t ^ 2 + 3 * otherParam t ^ 2 = 1 := by
  have h : 0 ≤ (1 - firstParam t ^ 2) / 3 := le_trans (by norm_num) (argument_lower ht)
  unfold otherParam
  rw [Real.sq_sqrt h]
  ring

private theorem curve_orthogonal {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve t * (curve t)ᵀ = 1 := by
  rw [curve, quaternion_orthogonality, unit_params ht]
  exact Matrix.diagonal_one

private theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)

private theorem normalized_of_params {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : |firstParam t| = 1 / 2) (hb : otherParam t = 1 / 2) :
    NormalizedHadamard (curve t) := by
  refine ⟨curve_orthogonal ht, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [curve, quaternionMatrix, Matrix.cons_val_two, Matrix.cons_val_three,
      ha, hb, sqrt_four]

private theorem endpoint_zero : NormalizedHadamard (curve 0) := by
  apply normalized_of_params (by norm_num)
  · norm_num [firstParam]
  · unfold otherParam
    rw [show (1 - firstParam 0 ^ 2) / 3 = ((1 : ℝ) / 2) ^ 2 by norm_num [firstParam]]
    exact Real.sqrt_sq (by norm_num)

private theorem endpoint_one : NormalizedHadamard (curve 1) := by
  apply normalized_of_params (by norm_num)
  · norm_num [firstParam]
  · unfold otherParam
    rw [show (1 - firstParam 1 ^ 2) / 3 = ((1 : ℝ) / 2) ^ 2 by norm_num [firstParam]]
    exact Real.sqrt_sq (by norm_num)

private theorem endpoint_distinct : curve 0 ≠ curve 1 := by
  intro h
  have hc := congrArg (fun U : RealMatrix 4 => U 0 0) h
  change firstParam 0 = firstParam 1 at hc
  norm_num [firstParam] at hc

private theorem curve_energy_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    energy (curve t) ≤ 16 - 8 * Real.sqrt 3 := by
  have hb : 0 ≤ otherParam t := Real.sqrt_nonneg _
  have hbhalf : (1 : ℝ) / 2 ≤ otherParam t := by
    apply (sq_le_sq₀ (by norm_num) hb).mp
    unfold otherParam
    rw [Real.sq_sqrt (le_trans (by norm_num) (argument_lower ht))]
    linarith [argument_lower ht]
  have hprod : 0 ≤ |firstParam t| * (3 * otherParam t - |firstParam t|) :=
    mul_nonneg (abs_nonneg _) (by linarith [first_bounded ht])
  have hsq : 3 ≤ (|firstParam t| + 3 * otherParam t) ^ 2 := by
    nlinarith [unit_params ht, sq_abs (firstParam t), hprod]
  have hsum : Real.sqrt 3 ≤ |firstParam t| + 3 * otherParam t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num)]
    exact hsq
  unfold energy curve
  rw [quaternion_entry_sum, abs_of_nonneg hb]
  norm_num [sqrt_four]
  linarith

private theorem bound_strict : 16 - 8 * Real.sqrt 3 < (2 - Real.sqrt 2) * 4 := by
  have hthree : (12 : ℝ) / 7 < Real.sqrt 3 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have htwo : Real.sqrt 2 < (10 : ℝ) / 7 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

theorem lower_barrier :
    ∃ (n : ℕ) (U : ℝ → RealMatrix n) (b : ℝ),
      0 < n ∧ ContinuousOn U (Set.Icc 0 1) ∧
      NormalizedHadamard (U 0) ∧ NormalizedHadamard (U 1) ∧ U 0 ≠ U 1 ∧
      b < (2 - Real.sqrt 2) * (n : ℝ) ∧
      ∀ t ∈ Set.Icc 0 1, U t * (U t)ᵀ = 1 ∧ energy (U t) ≤ b := by
  refine ⟨4, curve, 16 - 8 * Real.sqrt 3, by norm_num, curve_continuous.continuousOn,
    endpoint_zero, endpoint_one, endpoint_distinct, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using bound_strict
  · exact fun _ ht => ⟨curve_orthogonal ht, curve_energy_le ht⟩

end OMA.P_mo_151893

theorem OMA.solution : type_of% @OMA.S_mo_151893.main := by
  exact OMA.P_mo_151893.lower_barrier
