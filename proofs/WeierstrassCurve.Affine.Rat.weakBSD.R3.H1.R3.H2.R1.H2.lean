import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1
import Mathlib

open Complex Filter Asymptotics Topology UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1.H2 := by
  intro N _ f a ha0 hcoef y hy
  have hΓ : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    have := CongruenceSubgroup.strictPeriods_Gamma0 N
    rw [this]
    exact AddSubgroup.mem_zmultiples 1
  have him : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have hs := ModularForm.hasSum_qExpansion (h := 1) f one_pos hΓ (ofComplex (Complex.I * (y : ℂ)))
  rw [← hs.tsum_eq]
  congr 1
  ext n
  have hq : Function.Periodic.qParam 1 ((ofComplex (Complex.I * (y : ℂ)) : ℍ) : ℂ) ^ n =
      (Real.exp (-(2 * Real.pi * n * y)) : ℂ) := by
    rw [ofComplex_apply_of_im_pos him]
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hq]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [ha0, CuspFormClass.qExpansion_coeff_zero f one_pos hΓ]
  · rw [hcoef n h0]
