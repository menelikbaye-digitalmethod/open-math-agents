import OMAStatements.S_mo_446022
import Mathlib

namespace OMA_mo_446022

open OMA.S_mo_446022

private lemma norm_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma cos_norm_isPositiveDefinite :
    IsPositiveDefinite (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by
  intro n x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, norm_sub_rev]
  · intro v
    have hquad : star v ⬝ᵥ (Matrix.of fun i j => Real.cos ‖x i - x j‖).mulVec v =
        (∑ i : Fin n, v i * Real.cos (x i 0)) ^ 2 +
        (∑ i : Fin n, v i * Real.sin (x i 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, sq, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnorm : ‖x i - x j‖ = |x i 0 - x j 0| := norm_fin1 (x i - x j)
      rw [hnorm, Real.cos_abs, Real.cos_sub]
      ring
    rw [hquad]
    positivity

end OMA_mo_446022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro hmain
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) :=
    Real.continuous_cos.comp continuous_norm
  have hpd := hmain 1 (by norm_num) Real.cos (1 / 2) (by norm_num) (by norm_num)
    hcont OMA_mo_446022.cos_norm_isPositiveDefinite
  let e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  have he0 : e 0 = 1 := rfl
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![0, (Real.pi ^ 2) • e, (2 * Real.pi ^ 2) • e]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpd 3 x)).2 (fun _ => 1)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_smul : ∀ c : ℝ, ‖c • e‖ = |c| := fun c => by
    rw [OMA_mo_446022.norm_fin1]
    simp [he0]
  have h00 : Real.cos (‖x 0 - x 0‖ ^ (1 / 2 : ℝ)) = 1 := by simp
  have h11 : Real.cos (‖x 1 - x 1‖ ^ (1 / 2 : ℝ)) = 1 := by simp
  have h22 : Real.cos (‖x 2 - x 2‖ ^ (1 / 2 : ℝ)) = 1 := by simp
  have h01 : Real.cos (‖x 0 - x 1‖ ^ (1 / 2 : ℝ)) = -1 := by
    have h1 : ‖x 0 - x 1‖ = Real.pi ^ 2 := by
      change ‖(0 : EuclideanSpace ℝ (Fin 1)) - (Real.pi ^ 2) • e‖ = Real.pi ^ 2
      rw [zero_sub, norm_neg, hnorm_smul, abs_of_nonneg (sq_nonneg _)]
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq hpi.le, Real.cos_pi]
  have h10 : Real.cos (‖x 1 - x 0‖ ^ (1 / 2 : ℝ)) = -1 := by
    rw [norm_sub_rev]; exact h01
  have h12 : Real.cos (‖x 1 - x 2‖ ^ (1 / 2 : ℝ)) = -1 := by
    have h1 : ‖x 1 - x 2‖ = Real.pi ^ 2 := by
      change ‖(Real.pi ^ 2) • e - (2 * Real.pi ^ 2) • e‖ = Real.pi ^ 2
      rw [← sub_smul, hnorm_smul]
      have : Real.pi ^ 2 - 2 * Real.pi ^ 2 = -(Real.pi ^ 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq hpi.le, Real.cos_pi]
  have h21 : Real.cos (‖x 2 - x 1‖ ^ (1 / 2 : ℝ)) = -1 := by
    rw [norm_sub_rev]; exact h12
  have h02 : Real.cos (‖x 0 - x 2‖ ^ (1 / 2 : ℝ)) = Real.cos (Real.sqrt 2 * Real.pi) := by
    have h1 : ‖x 0 - x 2‖ = 2 * Real.pi ^ 2 := by
      change ‖(0 : EuclideanSpace ℝ (Fin 1)) - (2 * Real.pi ^ 2) • e‖ = 2 * Real.pi ^ 2
      rw [zero_sub, norm_neg, hnorm_smul, abs_of_nonneg (by positivity)]
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpi.le]
  have h20 : Real.cos (‖x 2 - x 0‖ ^ (1 / 2 : ℝ)) = Real.cos (Real.sqrt 2 * Real.pi) := by
    rw [norm_sub_rev]; exact h02
  have hcos_neg : Real.cos (Real.sqrt 2 * Real.pi) < 0 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    Fin.sum_univ_three, h00, h11, h22, h01, h10, h12, h21, h02, h20] at hpsd
  linarith
