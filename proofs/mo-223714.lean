import OMAStatements.S_mo_223714
import Mathlib

open OMA.S_mo_223714

namespace OMA.P223714

lemma rad_eq : rad (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h109 : Nat.Prime 109 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have : (2 * (3 ^ 10 * 109) * 23 ^ 5).primeFactors = {2, 3, 109, 23} := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), h2.primeFactors, h3.primeFactors, h109.primeFactors,
      h23.primeFactors]
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
  unfold rad
  rw [this]
  decide +kernel

end OMA.P223714

theorem OMA.solution : type_of% @OMA.S_mo_223714.main := by
  have k1 : 15042 ^ 16299 ≤ (23 ^ 5) ^ 10000 := by decide +kernel
  have k2 : (23 ^ 5) ^ 100 < 15042 ^ 163 := by decide +kernel
  have hr : (0 : ℝ) < Real.log (15042 : ℝ) := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) < Real.log ((23 : ℝ) ^ 5) := Real.log_pos (by norm_num)
  have l1 : Real.log (((15042 : ℕ) : ℝ) ^ 16299) ≤ Real.log ((((23 : ℕ) ^ 5 : ℕ) : ℝ) ^ 10000) :=
    Real.log_le_log (by positivity) (by exact_mod_cast k1)
  have l2 : Real.log ((((23 : ℕ) ^ 5 : ℕ) : ℝ) ^ 100) < Real.log (((15042 : ℕ) : ℝ) ^ 163) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast k2)
  rw [Real.log_pow, Real.log_pow] at l1 l2
  push_cast at l1 l2
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [OMA.P223714.rad_eq, le_div_iff₀ (by push_cast; exact hr)]
    push_cast
    have e : ((23 : ℝ) ^ 5) = 6436343 := by norm_num
    rw [e]
    nlinarith
  · rw [OMA.P223714.rad_eq, div_lt_iff₀ (by push_cast; exact hr)]
    push_cast
    have e : ((23 : ℝ) ^ 5) = 6436343 := by norm_num
    rw [e]
    nlinarith
