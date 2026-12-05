import OMAStatements.S_oeis_a355407
import Mathlib


open Finset PowerSeries OMA.S_oeis_a355407 Nat

noncomputable def f : PowerSeries ℚ := (1 - X) * (1 - 2 * X)⁻¹

lemma hf : f * (1 - 2 * X) = 1 - X := by
  rw [f, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

lemma hs : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [f])

lemma hc (k : ℕ) : coeff k (logOf f) = ((2 : ℚ) ^ k - 1) / k := by
  have h1 := congrArg (substAlgHom hs) (show derivative ℚ (log ℚ) * (1 + X) = 1 by
    rw [deriv_log]; ext (_|n) <;> simp [mul_add, coeff_succ_mul_X, pow_succ])
  have h2 := congrArg (derivative ℚ) hf
  simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h1
  simp [two_mul] at h2
  have h3 : derivative ℚ (logOf f) = mk fun n => (2:ℚ) ^ (n + 1) - 1 := by
    rw [(eq_inv_iff_mul_eq_one (by simp)).2 (by
      ext (_|_|n) <;> simp [mul_sub, sub_mul, two_mul, mul_add, ← mul_assoc, coeff_succ_mul_X, pow_succ] <;> ring : (mk fun n => (2:ℚ) ^ (n + 1) - 1) * ((1 - X) * (1 - 2 * X)) = 1),
      eq_inv_iff_mul_eq_one (by simp), logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero]
    linear_combination (2 - subst (f - 1) (derivative ℚ (log ℚ)) * derivative ℚ f * (1 - 2 * X)) * hf + derivative ℚ f * (1 - 2 * X) ^ 2 * h1 + (1 - 2 * X) * h2
  rcases k with _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf, f]
  · have h := congrArg (coeff n) h3
    rw [coeff_derivative, coeff_mk] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_oeis_a355407.main := by
  intro p hp
  have := Fact.mk hp
  refine ⟨∑ k ∈ range (p + 1), (p ! / k : ℤ) * (2 ^ k - 1) * (3 + (p - k)).choose 3, ?_, ?_⟩
  · rw [a, egf, ← f, (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (mk_add_choose_mul_one_sub_pow_eq_one _ 3), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [hc, coeff_mk]
    rcases k.eq_zero_or_pos with rfl | h
    · simp
    rw [Int.cast_div (by exact_mod_cast Nat.dvd_factorial h (by simp at hk; omega)) (by positivity)]
    push_cast
    ring
  · rw [sum_range_succ, sub_neg_eq_add, add_assoc]
    refine dvd_add (dvd_sum fun k hk => ?_) ?_
    · rcases k.eq_zero_or_pos with rfl | h
      · simp
      refine (Int.dvd_div_of_mul_dvd ?_).mul_right _ |>.mul_right _
      rw [← Nat.mul_factorial_pred hp.ne_zero, mul_comm]
      exact_mod_cast mul_dvd_mul_left p (Nat.dvd_factorial h (by simp at hk; omega))
    rw [← Nat.mul_factorial_pred hp.ne_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
    simp [ZMod.wilsons_lemma, ZMod.pow_card]; ring
