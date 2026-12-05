import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2

/-! Proof of Erdos1052.erdos_1052.R5.H2.R3.H2.R2.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H1

open Finset
open scoped BigOperators

theorem h1_93626 :
    ∀ n q e : ℕ, 0 < n → Even e → (1 + q ^ e) % 8 = 2 →
      1 + q ^ e ∣ 2 * n →
      (1 + q ^ e) / 2 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p := by
  intro n q e hn heven hmod8 hdvd
  set M := (1 + q ^ e) / 2
  have h2M : 2 * M = 1 + q ^ e := by omega
  have hM_odd : M % 2 = 1 := by omega
  have hM_pos : 0 < M := by omega
  have hM_dvd_n : M ∣ n := by
    rcases hdvd with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  rcases heven with ⟨k, rfl⟩
  have hsq : 2 * M = 1 + (q ^ k) ^ 2 := by rw [h2M, ← pow_mul, mul_two]
  have hsub : M.primeFactors ⊆ n.primeFactors.filter (fun p => p % 4 = 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    have hpn : p ∣ n := dvd_trans hpM hM_dvd_n
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn.ne'⟩, ?_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hpM with ⟨c, hc⟩
      omega
    have : Fact p.Prime := ⟨hpp⟩
    have hp_dvd_sq : p ∣ 1 + (q ^ k) ^ 2 := by rw [← hsq]; exact dvd_mul_of_dvd_right hpM 2
    have hz : ((1 + (q ^ k) ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sq
    have hex : IsSquare (-1 : ZMod p) := by
      refine ⟨(q ^ k : ZMod p), ?_⟩
      push_cast at hz
      linear_combination -hz
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hex
    have hodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hpp with rfl | h
      · exact absurd rfl hp2
      · exact h
    omega
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hM_pos.ne']
  have hd1 : (∏ p ∈ M.primeFactors, p ^ M.factorization p) ∣
      ∏ p ∈ M.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hM_pos.ne' hn.ne').mpr hM_dvd_n p)
  have hd2 : (∏ p ∈ M.primeFactors, p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact dvd_trans hd1 hd2

end OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H1.h1_93626
