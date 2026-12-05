import OMAStatements.S_mo_263756
import Mathlib

open Finset PowerSeries OMA.S_mo_263756

theorem OMA.solution : type_of% @OMA.S_mo_263756.main := by
  intro N k hN hk ω hw z n
  have hd : rescale (ω ^ k) (denominator N k ω) = denominator N k ω := by
    ext r
    simp only [coeff_rescale, denominator, coeff_mk]
    by_cases he : ω ^ r = 1
    · simp [pow_right_comm ω k r, he]
    · have hz := geom_sum_eq he N
      rw [pow_right_comm ω r N, hw.pow_eq_one, one_pow, sub_self, zero_div] at hz
      simp only [← pow_mul, Nat.mul_comm r] at hz
      simp [hz]
  have hc : constantCoeff (denominator N k ω) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [denominator, hN.ne', Nat.factorial_ne_zero]
  have hi : rescale (ω ^ k) (denominator N k ω)⁻¹ = (denominator N k ω)⁻¹ :=
    (eq_inv_iff_mul_eq_one hc).mpr <| by
      simpa only [map_mul, hd, map_one] using congrArg (rescale (ω ^ k)) (PowerSeries.inv_mul_cancel _ hc)
  unfold polynomialValue
  rw [show generating N k ω (affinityShift N k ω + ω ^ k * z) =
        rescale (ω ^ k) (generating N k ω z) by
      unfold generating
      rw [map_mul, hi, rescale_rescale]
      congr 1
      unfold affinityShift
      ring, coeff_rescale]
  ring
