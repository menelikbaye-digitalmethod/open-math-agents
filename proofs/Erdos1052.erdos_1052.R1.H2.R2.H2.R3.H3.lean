import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H3
-- Credit: @josephcsoti
-- Uses helper lemmas declared in the merged reductions Erdos1052.erdos_1052.R1 and
-- Erdos1052.erdos_1052.R1.H2.R2 (prod_eq_two_mul, card_primeFactors_le, two_dvd_of_isUnitaryPerfect, ...).

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

namespace OMA.E1Aux

lemma pinch {x y r c d : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hxc : x ≤ c) (hyd : y ≤ d) (hcd : (1 + c) * (1 + d) ≤ 3 / 2) (hc : 0 ≤ c)
    (h : (1 + x) * (1 + y) * r = 2) : 4 / 3 ≤ r := by
  have h1 : (1 + x) * (1 + y) ≤ (1 + c) * (1 + d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : (1 + x) * (1 + y) * r ≤ 3 / 2 * r :=
    mul_le_mul_of_nonneg_right (h1.trans hcd) hr
  linarith

lemma rest_nonneg (n : ℕ) (S : Finset ℕ) :
    (0 : ℚ) ≤ ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
  Finset.prod_nonneg (fun p _ => by positivity)

end OMA.E1Aux

open OMA.E1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn ha4 h5 h
  refine ⟨card_primeFactors_le hn, ?_⟩
  have ha : 2 ≤ padicValNat 2 n := by omega
  have he : 1 ≤ n.factorization 5 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_five hn.2.ne' h5
  have h4 : (4 : ℚ) ≤ 2 ^ padicValNat 2 n :=
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha
  have h5' : (5 : ℚ) ≤ 5 ^ n.factorization 5 :=
    calc (5 : ℚ) = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) he
  exact pinch (by positivity) (by positivity) (rest_nonneg n _)
    (inv_anti₀ (by norm_num) h4) (inv_anti₀ (by norm_num) h5') (by norm_num) (by norm_num) h
