import OMAStatements.S_mo_103974
import Mathlib

-- If Re x is nonnegative, then |exp(-x)| and |exp(-kx)| are at most 1, so the real part of the
-- left-hand side is at least Re x + Re a - |b| - |c|, which is positive.

namespace OMA.P_mo_103974

theorem re_ge (b z : ℂ) (hz : 0 ≤ z.re) : -‖b‖ ≤ (b * Complex.exp (-z)).re := by
  have h1 : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h2 : ‖b * Complex.exp (-z)‖ ≤ ‖b‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have h3 := abs_le.mp ((Complex.abs_re_le_norm (b * Complex.exp (-z))))
  linarith [h3.1]

end OMA.P_mo_103974

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk hcond x hx
  by_contra hneg
  push_neg at hneg
  have hkx : 0 ≤ ((k : ℂ) * x).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hk.le hneg
  have e1 := OMA.P_mo_103974.re_ge b x hneg
  have e2 := OMA.P_mo_103974.re_ge c ((k : ℂ) * x) hkx
  have hre := congrArg Complex.re hx
  simp only [Complex.add_re, Complex.zero_re] at hre
  linarith
