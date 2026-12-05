import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib.Tactic

/-!
# Step Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H3
Credit: @JustinFleenor
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H3 := by
  intro n _ hprod ha1
  refine ⟨?_, ?_⟩
  · set a := n.factorization 2
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hdvd_2n : 2 ^ a + 1 ∣ 2 * n := by
      rw [add_comm, ← hprod]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have h2n_eq : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
      have hmul : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
      calc
        2 * n = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [hmul]
        _ = 2 ^ (a + 1) * (n / 2 ^ a) := by ring
    rw [h2n_eq] at hdvd_2n
    have hnot2 : ¬ 2 ∣ 2 ^ a + 1 := by
      have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
      (((Nat.prime_two.coprime_iff_not_dvd).mpr hnot2).symm).pow_right (a + 1)
    exact hcop.dvd_of_dvd_mul_left hdvd_2n
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp_mem, hp2, hnot⟩ := hp
    rw [not_or] at hnot
    obtain ⟨hneven, hnp4⟩ := hnot
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
    have hp4 : p % 4 = 3 := by omega
    have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hneven
    refine ⟨hp4, hodd, ?_⟩
    obtain ⟨k, hk⟩ := hodd
    have hsq : (p ^ 2) % 4 = 1 := by
      rw [sq, Nat.mul_mod, hp4]
    have hpow : p ^ n.factorization p = (p ^ 2) ^ k * p := by
      rw [hk]
      ring
    have hmod4 : p ^ n.factorization p % 4 = 3 := by
      rw [hpow, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]
      rfl
    have h4dvd : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
