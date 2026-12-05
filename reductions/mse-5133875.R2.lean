import OMAStatements.S_mse_5133875
import Mathlib

namespace OMA.R_mse_5133875_R2

open Finset Filter OMA.S_mse_5133875
open scoped Topology

def H1 : Prop := ∀ index : ℕ, 1 ≤ index →
  HasSum (fun harmonic : ℕ =>
    ((((1 : ℂ) + ((2 * Real.pi * ((harmonic : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ (index + 1))⁻¹).re)
    (Q index / (2 * (Real.exp 1 - 1) ^ (index + 1) * index.factorial))

def H2 : Prop := ∃ threshold : ℕ, ∀ exponent : ℕ, threshold ≤ exponent →
  let base : ℂ := 1 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  4 * (‖base‖ / (4 * Real.pi)) ^ exponent < |Real.cos ((exponent : ℝ) * base.arg)|

private theorem sum_pairs (terms : ℕ → ℝ) (length : ℕ) :
    ∑ index ∈ range (2 * length), terms index =
    ∑ index ∈ range length, (terms (2 * index) + terms (2 * index + 1)) := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [show 2 * (length + 1) = (2 * length + 1) + 1 by omega,
        sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

theorem first_harmonic (exponent : ℕ) (frequency : ℝ) :
    (((1 : ℂ) + (frequency : ℂ) * Complex.I) ^ exponent).re =
    ∑ index ∈ range (exponent + 1), (-1 : ℝ) ^ index *
      (exponent.choose (2 * index) : ℝ) * frequency ^ (2 * index) := by
  let term (index : ℕ) := (((frequency : ℂ) * Complex.I) ^ index * (exponent.choose index : ℂ)).re
  have even_power (index : ℕ) : ((frequency : ℂ) * Complex.I) ^ (2 * index) =
      ((frequency ^ (2 * index) * (-1 : ℝ) ^ index : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I 2 index, Complex.I_sq]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have even_term (index : ℕ) : term (2 * index) =
      (-1 : ℝ) ^ index * (exponent.choose (2 * index) : ℝ) * frequency ^ (2 * index) := by
    dsimp only [term]
    rw [even_power]
    rw [Complex.re_ofReal_mul, Complex.natCast_re]
    ring
  have odd_term (index : ℕ) : term (2 * index + 1) = 0 := by
    dsimp only [term]
    rw [pow_succ, even_power]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  have extended : ∑ index ∈ range (2 * (exponent + 1)), term index =
      ∑ index ∈ range (exponent + 1), term index := by
    rw [two_mul, sum_range_add]
    have zero_tail : (∑ index ∈ range (exponent + 1), term (exponent + 1 + index)) = 0 := by
      apply sum_eq_zero
      intro index _
      simp [term, Nat.choose_eq_zero_of_lt (show exponent < exponent + 1 + index by omega)]
    rw [zero_tail, add_zero]
  calc
    _ = ∑ index ∈ range (exponent + 1), term index := by
      rw [add_comm (1 : ℂ), add_pow, Complex.re_sum]
      simp only [term, one_pow, mul_one]
    _ = _ := by rw [← extended, sum_pairs]; simp only [even_term, odd_term, add_zero]

private theorem inverse_cosine (base : ℂ) (nonzero : base ≠ 0) (exponent : ℕ) :
    ((base ^ exponent)⁻¹).re = Real.cos ((exponent : ℝ) * base.arg) / ‖base‖ ^ exponent := by
  have polar : (base ^ exponent).re = ‖base‖ ^ exponent * Real.cos ((exponent : ℝ) * base.arg) := by
    calc
      _ = ((((‖base‖ : ℝ) : ℂ) * Complex.exp ((base.arg : ℂ) * Complex.I)) ^ exponent).re := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        have angle : (exponent : ℂ) * ((base.arg : ℂ) * Complex.I) =
            (((exponent : ℝ) * base.arg : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [angle, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have positive : 0 < ‖base‖ ^ exponent := pow_pos (norm_pos_iff.mpr nonzero) _
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow, polar]
  field_simp

private theorem tail_term (exponent index : ℕ) (large : 2 ≤ exponent) :
    |((((1 : ℂ) + ((2 * Real.pi * ((index : ℝ) + 2) : ℝ) : ℂ) * Complex.I) ^ exponent)⁻¹).re| ≤
    4 * (4 * Real.pi)⁻¹ ^ exponent * (1 / ((index : ℝ) + 1) - 1 / ((index : ℝ) + 2)) := by
  let height : ℝ := (index : ℝ) + 2
  let base : ℂ := 1 + ((2 * Real.pi * height : ℝ) : ℂ) * Complex.I
  have height_bound : 2 ≤ height := by dsimp [height]; linarith only [Nat.cast_nonneg (α := ℝ) index]
  have height_pos : 0 < height := by linarith
  have before_pos : 0 < height - 1 := by linarith
  have imaginary : base.im = 2 * Real.pi * height := by simp [base, Complex.mul_im]
  have amplitude : 2 * Real.pi * height ≤ ‖base‖ := imaginary ▸ Complex.im_le_norm base
  have bound_base : ‖base‖⁻¹ ≤ (2 * Real.pi * height)⁻¹ := inv_anti₀ (by positivity) amplitude
  have factor : (2 * Real.pi * height)⁻¹ = (4 * Real.pi)⁻¹ * (2 / height) := by
    have pi_nonzero := Real.pi_ne_zero
    field_simp; ring
  have ratio : 2 / height ≤ 1 := (div_le_iff₀ height_pos).mpr (by simpa using height_bound)
  have weight : (2 / height) ^ 2 ≤ 4 * (1 / (height - 1) - 1 / height) := by
    field_simp; nlinarith
  have previous : (index : ℝ) + 1 = height - 1 := by dsimp [height]; ring
  change |((base ^ exponent)⁻¹).re| ≤ 4 * (4 * Real.pi)⁻¹ ^ exponent * (1 / ((index : ℝ) + 1) - 1 / height)
  rw [previous]
  calc
    _ ≤ ‖(base ^ exponent)⁻¹‖ := Complex.abs_re_le_norm _
    _ = ‖base‖⁻¹ ^ exponent := by rw [norm_inv, norm_pow, inv_pow]
    _ ≤ (2 * Real.pi * height)⁻¹ ^ exponent := pow_le_pow_left₀ (by positivity) bound_base _
    _ = (4 * Real.pi)⁻¹ ^ exponent * (2 / height) ^ exponent := by rw [factor, mul_pow]
    _ ≤ (4 * Real.pi)⁻¹ ^ exponent * (2 / height) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ratio large) (by positivity)
    _ ≤ _ := by simpa only [mul_left_comm, mul_assoc, mul_comm] using
      (mul_le_mul_of_nonneg_left weight (show 0 ≤ (4 * Real.pi)⁻¹ ^ exponent by positivity))

private theorem telescope (terms : ℕ → ℝ) (length : ℕ) :
    ∑ index ∈ range length, (terms index - terms (index + 1)) = terms 0 - terms length := by
  induction length with
  | zero => simp
  | succ length ih => rw [sum_range_succ, ih]; ring

theorem harmonic_error (exponent : ℕ) (large : 2 ≤ exponent) (value : ℝ)
    (series : HasSum (fun harmonic : ℕ =>
      ((((1 : ℂ) + ((2 * Real.pi * ((harmonic : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ exponent)⁻¹).re) value) :
    |value - ((((1 : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ exponent)⁻¹).re| ≤
      4 * (4 * Real.pi)⁻¹ ^ exponent := by
  let term (index : ℕ) := ((((1 : ℂ) + ((2 * Real.pi * ((index : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ exponent)⁻¹).re
  let scale : ℝ := 4 * (4 * Real.pi)⁻¹ ^ exponent
  let weight (index : ℕ) : ℝ := 1 / ((index : ℝ) + 1)
  have each (index : ℕ) : |term (index + 1)| ≤ scale * (weight index - weight (index + 1)) := by
    have shift : ((index + 1 : ℕ) : ℝ) + 1 = (index : ℝ) + 2 := by push_cast; ring
    simpa only [term, scale, weight, shift] using tail_term exponent index large
  have partial_sum (length : ℕ) : |∑ index ∈ range length, term (index + 1)| ≤ scale := by
    calc
      _ ≤ ∑ index ∈ range length, |term (index + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ index ∈ range length, scale * (weight index - weight (index + 1)) := sum_le_sum fun index _ => each index
      _ = scale * (weight 0 - weight length) := by rw [← mul_sum, telescope]
      _ ≤ scale := by
        have initial : weight 0 = 1 := by norm_num [weight]
        have nonnegative : 0 ≤ weight length := by dsimp [weight]; positivity
        have scale_nonneg : 0 ≤ scale := by dsimp [scale]; positivity
        rw [initial]
        nlinarith only [mul_nonneg scale_nonneg nonnegative]
  have head : term 0 = ((((1 : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ exponent)⁻¹).re := by simp [term]
  rw [← head]
  change HasSum term value at series
  apply le_of_tendsto ((series.tendsto_sum_nat.sub_const (term 0)).abs)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with length positive
  obtain ⟨length, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show length ≠ 0 by omega)
  simpa only [sum_range_succ', add_sub_cancel_right] using partial_sum length

theorem main : H1 → H2 → type_of% @OMA.S_mse_5133875.main := by
  intro fourier separation
  obtain ⟨threshold, gap⟩ := separation
  refine ⟨max threshold 1, fun index past => ?_⟩
  let exponent := index + 1
  let base : ℂ := 1 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  let head := ((base ^ exponent)⁻¹).re
  let scale : ℝ := 2 * (Real.exp 1 - 1) ^ exponent * index.factorial
  have index_pos := (le_max_right threshold 1).trans past
  have large : 2 ≤ exponent := by dsimp [exponent]; omega
  have base_re : base.re = 1 := by simp [base, Complex.mul_re]
  have nonzero : base ≠ 0 := by intro hz; rw [hz] at base_re; norm_num at base_re
  have radius_pos := pow_pos (norm_pos_iff.mpr nonzero) exponent
  have normsq_pos := Complex.normSq_pos.mpr (pow_ne_zero exponent nonzero)
  have scale_pos : 0 < scale := by
    have exp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    have factorial_pos := Nat.factorial_pos index
    dsimp only [scale]; positivity
  have phase := gap exponent ((le_max_left threshold 1).trans (past.trans (by dsimp [exponent]; omega)))
  change 4 * (‖base‖ / (4 * Real.pi)) ^ exponent < |Real.cos ((exponent : ℝ) * base.arg)| at phase
  have dominates : 4 * (4 * Real.pi)⁻¹ ^ exponent < |head| := by
    dsimp only [head]
    rw [inverse_cosine base nonzero exponent, abs_div, abs_of_pos radius_pos]
    apply (lt_div_iff₀ radius_pos).mpr
    calc
      _ = 4 * (‖base‖ / (4 * Real.pi)) ^ exponent := by rw [div_eq_mul_inv, mul_pow]; ring
      _ < _ := phase
  have error := harmonic_error exponent large (Q index / scale) (fourier index index_pos)
  change |Q index / scale - head| ≤ 4 * (4 * Real.pi)⁻¹ ^ exponent at error
  have close := abs_lt.mp (error.trans_lt dominates)
  have polynomial : (base ^ exponent).re = P index := first_harmonic exponent (2 * Real.pi)
  have coefficient : head = P index / Complex.normSq (base ^ exponent) := by rw [← polynomial, ← Complex.inv_re]
  rcases lt_trichotomy head 0 with neg | zero | pos
  · rw [abs_of_neg neg] at close
    have numerator : P index < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ normsq_pos).mp (show P index / _ < 0 from coefficient ▸ neg)
    have other : Q index < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ scale_pos).mp (show Q index / scale < 0 by linarith [close.2])
    rw [sign_neg numerator, sign_neg other]
  · rw [zero, abs_zero] at dominates
    exact (not_lt_of_ge (by positivity) dominates).elim
  · rw [abs_of_pos pos] at close
    have numerator : 0 < P index := (div_pos_iff_of_pos_right normsq_pos).mp (coefficient ▸ pos)
    have other : 0 < Q index := (div_pos_iff_of_pos_right scale_pos).mp (by linarith [close.1])
    rw [sign_pos numerator, sign_pos other]

end OMA.R_mse_5133875_R2
