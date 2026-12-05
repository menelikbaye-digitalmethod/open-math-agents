import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41
import Mathlib.Tactic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := hpp.odd_of_ne_two hp2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have h1 : (1 + p ^ n.factorization p) ∣
        ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem _ hp
    rw [hprod, hfac, pow_one] at h1
    rwa [add_comm] at h1
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with
      ⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      intro h
      obtain ⟨k, hk⟩ := hrodd
      omega
    have hr_dvd_2n : r ∣ 2 * n := hrdvd.trans hdvd
    have hr_dvd_n : r ∣ n := by
      rcases hrp.prime.dvd_mul.mp hr_dvd_2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h) hr2
      · exact h
    have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hr_dvd_n, hn0⟩
    have hple : p ≤ r := hmin r hr_mem hr2
    obtain ⟨t, ht⟩ := hpodd
    have hk_eq : p + 1 = 2 * (t + 1) := by omega
    have hr_dvd_k : r ∣ t + 1 := by
      rw [hk_eq] at hrdvd
      rcases hrp.prime.dvd_mul.mp hrdvd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h) hr2
      · exact h
    have hr_le : r ≤ t + 1 := Nat.le_of_dvd (by omega) hr_dvd_k
    have hp_ge : 2 ≤ p := hpp.two_le
    omega
