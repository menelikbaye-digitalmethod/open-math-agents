import OMAStatements.S_mo_432947
import Mathlib

open OMA.S_mo_432947

namespace am23_432947

lemma bound (k : ℕ) : (3 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    set a := Nat.centralBinom k
    set b := Nat.centralBinom (k + 1)
    have h2 : (k + 1) * (3 * (k + 1) + 1) * 0 = 0 := by ring
    have key : (k + 1) ^ 2 * ((3 * (k + 1) + 1) * b ^ 2) ≤ (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have e1 : (k + 1) ^ 2 * ((3 * (k + 1) + 1) * b ^ 2)
          = (3 * k + 4) * (4 * (2 * k + 1) ^ 2 * a ^ 2) := by
        have : ((k + 1) * b) ^ 2 = (2 * (2 * k + 1) * a) ^ 2 := by rw [h]
        have e : (k + 1) ^ 2 * b ^ 2 = 4 * (2 * k + 1) ^ 2 * a ^ 2 := by nlinarith [this]
        calc (k + 1) ^ 2 * ((3 * (k + 1) + 1) * b ^ 2)
            = (3 * k + 4) * ((k + 1) ^ 2 * b ^ 2) := by ring
          _ = _ := by rw [e]
      rw [e1, pow_succ]
      have e3 : (3 * k + 4) * (4 * (2 * k + 1) ^ 2) ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
        nlinarith [sq_nonneg k]
      calc (3 * k + 4) * (4 * (2 * k + 1) ^ 2 * a ^ 2)
          = ((3 * k + 4) * (4 * (2 * k + 1) ^ 2)) * a ^ 2 := by ring
        _ ≤ (16 * (k + 1) ^ 2 * (3 * k + 1)) * a ^ 2 := Nat.mul_le_mul_right _ e3
        _ = 16 * (k + 1) ^ 2 * ((3 * k + 1) * a ^ 2) := by ring
        _ ≤ 16 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ = (k + 1) ^ 2 * (16 ^ k * 16) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

end am23_432947

theorem OMA.solution : type_of% @OMA.S_mo_432947.main := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  have hb := am23_432947.bound k
  have hb' : ((3 * k + 1 : ℝ)) * ((Nat.centralBinom k : ℝ)) ^ 2 ≤ 16 ^ k := by exact_mod_cast hb
  have hc : (Nat.choose (2 * k) k : ℝ) = Nat.centralBinom k := by
    rw [Nat.centralBinom_eq_two_mul_choose]
  rw [hc]
  have h256 : (256 : ℝ) ^ k = (16 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h256]
  have hpos : (0 : ℝ) < (16 ^ k) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : ((3 * k + 1 : ℝ) * (Nat.centralBinom k : ℝ) ^ 2) ^ 2 ≤ (16 ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb' 2
  have : (Nat.centralBinom k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 2 ≤ (Nat.centralBinom k : ℝ) ^ 4 * (3 * k + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith [this, h4]
