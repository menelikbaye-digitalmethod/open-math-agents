import OMAStatements.S_oeis_a016744
import Mathlib

-- Both sums from Mathlib: zeta(4) = pi^4/90, and the Bernoulli-Fourier cosine series at x = 1/2,
-- where (-1)^(n+1) = cos ((n+1) pi) and B_4(1/2) = (2/2^4 - 1) B_4.
open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a016744.main := by
  constructor
  · convert ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_four).div_const 16 using 1
    · rfl
    · ext; simp [mul_pow]; ring
    · simp; ring
  · convert ((hasSum_nat_add_iff' 1).mpr (hasSum_one_div_nat_pow_mul_cos two_ne_zero (x := 2⁻¹) (by norm_num))).div_const (-16) using 1
    · rfl
    · ext; rw [pow_succ, ← cos_nat_mul_pi]; push_cast; field_simp; ring_nf
    · rw [← bernoulliFun.eq_1, bernoulliFun_eval_half]; simp [show bernoulli 4 = -1 / 30 by decide +kernel]; ring
