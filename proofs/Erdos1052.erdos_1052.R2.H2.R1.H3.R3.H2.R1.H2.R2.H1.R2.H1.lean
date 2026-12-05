import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2
-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H2.R2.H1.R2
-- Credit: @dogaozden
namespace ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2_H1
open EuclideanGeometry 
open scoped BigOperators Classical
theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1
  intro a p r ha5 hae hp hr hp4 hr4 hdvd hr1
  have ha0 : a ≠ 0 := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have hq' : (r + 1) / (2 * p) = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [hq']
  refine ⟨?_, ?_, ?_⟩
  · have hc := Nat.coprime_ordCompl Nat.prime_two ha0
    have hm : Odd (a / 2 ^ a.factorization 2) := by
      first
        | exact Nat.coprime_two_left.mp hc
        | exact (Nat.coprime_two_left_iff_odd).mp hc
        | (rcases Nat.even_or_odd (a / 2 ^ a.factorization 2) with he | ho
           · exfalso
             have := Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp he) hc
             norm_num at this
           · exact ho)
    have hdec : 2 ^ a = (2 ^ (2 ^ a.factorization 2)) ^ (a / 2 ^ a.factorization 2) := by
      rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self a 2]
    rw [hdec]
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1 hm
    rw [one_pow] at this
    exact this
  · rcases Nat.even_or_odd q with ⟨t, ht⟩ | ho
    · exfalso
      have h4 : r + 1 = 4 * (p * t) := by rw [hq, ht]; ring
      omega
    · exact ho
  · have hX1 : 1 ≤ p * q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq; simp at hq
      · nlinarith
    have hr1' : r - 1 = 2 * (p * q - 1) := by
      have : r + 1 = 2 * (p * q) := by rw [hq]; ring
      omega
    have hv1 : 2 ^ a.factorization 2 ∣ p * q - 1 := by
      rw [hr1', pow_succ, mul_comm 2 (p * q - 1)] at hr1
      exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) hr1
    have hpd : 2 ^ (1 + p).factorization 2 ∣ 1 + p := Nat.ordProj_dvd (1 + p) 2
    have h1 : 2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ 1 + p :=
      (pow_dvd_pow 2 (min_le_left _ _)).trans hpd
    have h2 : 2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ p * q - 1 :=
      (pow_dvd_pow 2 (min_le_right _ _)).trans hv1
    have hsum : q * (1 + p) = (q + 1) + (p * q - 1) := by
      zify [hX1]; ring
    have h3 : 2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ (q + 1) + (p * q - 1) := by
      rw [← hsum]; exact Dvd.dvd.mul_left h1 q
    exact (Nat.dvd_add_left h2).mp h3
end ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2_H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2_H1.leaf