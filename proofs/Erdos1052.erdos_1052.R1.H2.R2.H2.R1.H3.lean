import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H3
-- Credit: @josephcsoti
-- Uses helper lemmas declared in the merged reductions Erdos1052.erdos_1052.R1 and
-- Erdos1052.erdos_1052.R1.H2.R2 (prod_eq_two_mul, card_primeFactors_le, two_dvd_of_isUnitaryPerfect, ...).

open OMA.R_Erdos1052_erdos_1052_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H3 := by
  intro n hn ha4 S R hbal
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn.2.ne'
  constructor
  · have hd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
    have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hmul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      calc 2 * n = 2 * (n / 2 ^ padicValNat 2 n * 2 ^ padicValNat 2 n) := by
            rw [Nat.div_mul_cancel hdvd2]
        _ = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by rw [pow_succ]; ring
    have hodd : (2 ^ padicValNat 2 n + 1) % 2 = 1 := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha
      rw [hb, pow_succ]; omega
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    rw [hmul] at hd
    exact hcop.dvd_of_dvd_mul_left hd
  · intro q hq
    obtain ⟨hqm, hq2, -⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have h1 : q ^ n.factorization q ∣
        (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) := by
      rw [hbal]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) _) _
    rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq] at h1
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [add_comm]; simp
    have h2 : (1 + 2 ^ padicValNat 2 n) *
        ((1 + q ^ n.factorization q) * ∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p)) = (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ S, (1 + p))) := by ring
    rw [h2] at h1
    exact hcop.dvd_of_dvd_mul_left h1
