import OMAStatements.S_oeis_a115362
import Mathlib

-- Problem: A115362: Row sums of ((1,x) + (x,x^2))^(-1)*((1,x)-(x,x^2))^(-1) (using Riordan array notation).
-- Credit: @ceejcake

/-! The coefficient sequence is the Dirichlet convolution of the constant sequence 1 with the
indicator of the powers of four. The L-series of 1 is zeta(s), and the L-series of the indicator
is the geometric series in 4^(-s), with sum (1 - 4^(-s))^(-1). The L-series of a convolution is
the product of the L-series. -/

namespace A115362Aux

open OMA.S_oeis_a115362

theorem coeff_eq : coefficients = LSeries.convolution 1 powerOfFour := by
  rw [LSeries.convolution_def]
  funext n
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (1 : ℕ → ℂ) a * powerOfFour b)]
  simp [coefficients]

theorem cpow_four_pow (s : ℂ) (k : ℕ) : (((4 ^ k : ℕ) : ℂ) ^ s) = ((4 : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ, Nat.cast_ofNat]

theorem norm_four_cpow (s : ℂ) (hs : 1 < s.re) : 1 < ‖(4 : ℂ) ^ s‖ := by
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.norm_natCast_cpow_of_pos (by norm_num)]
  push_cast
  exact Real.one_lt_rpow (by norm_num) (by linarith)

theorem hasSum_pow4 (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum powerOfFour s (1 - ((4 : ℂ) ^ s)⁻¹)⁻¹ := by
  have hinj : Function.Injective (fun k : ℕ => 4 ^ k) := Nat.pow_right_injective (by norm_num)
  unfold LSeriesHasSum
  rw [← hinj.hasSum_iff]
  · have h1 : ‖((4 : ℂ) ^ s)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (norm_four_cpow s hs)
    refine (hasSum_geometric_of_norm_lt_one h1).congr_fun (fun k => ?_)
    simp only [Function.comp_apply]
    rw [LSeries.term_of_ne_zero (by positivity), powerOfFour, if_pos ⟨k, rfl⟩, cpow_four_pow,
      inv_pow, one_div]
  · intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [LSeries.term_of_ne_zero hm0, powerOfFour, if_neg hm, zero_div]

end A115362Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a115362.main := by
  intro s hs
  have hL := (LSeriesHasSum_one hs).convolution (A115362Aux.hasSum_pow4 s hs)
  rw [← A115362Aux.coeff_eq] at hL
  have h2 : (2 : ℂ) ^ (-2 * s) = ((4 : ℂ) ^ s)⁻¹ := by
    rw [neg_mul, Complex.cpow_neg, Complex.cpow_ofNat_mul,
      show (4 : ℂ) = ((2 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) by norm_num, Complex.natCast_mul_natCast_cpow]
    push_cast
    ring
  rw [h2, div_eq_mul_inv]
  exact hL
