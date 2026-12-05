import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: every prime factor of 1 + q divides n, is not in P, hence is at most 11; expand the factorization over {2,3,5,7,11}

namespace OMA.P_Erdos1052_terminalsmooth

theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    ∀ q ∈ P, (∀ r ∈ P, ¬r ∣ 1+q) →
      1 + q = 2 ^ padicValNat 2 (1+q) * 3 ^ padicValNat 3 (1+q) * 5 ^ padicValNat 5 (1+q) *
        7 ^ padicValNat 7 (1+q) * 11 ^ padicValNat 11 (1+q) := by
  intro n hn h11 P q hq hno
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hqn, _, hq1⟩ := Finset.mem_filter.mp hq
  have hdvd : 1 + q ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqn
    rw [hprod] at h
    simpa [hq1] using h
  have hm0 : 1 + q ≠ 0 := by omega
  have hsub : (1 + q).primeFactors ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hr2, hr3, hr5, hr7, hr11'⟩ := hnot
    have hr2n : r ∣ 2 * n := hrd.trans hdvd
    have hrn : r ∣ n :=
      Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hrp Nat.prime_two).2 hr2) hr2n
    have hr11 : 11 < r := by
      by_contra hle
      have hle' : r ≤ 11 := by omega
      interval_cases r <;> first | omega | (norm_num at hrp)
    have hfac : n.factorization r = 1 := by
      have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn0 hrn
      by_contra hne1
      have h2 : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      have h3 := (h11 r).mp ⟨hrp, hr2, h2⟩
      omega
    exact hno r (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩, hr11, hfac⟩) hrd
  have hprodm := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hprodm
  rw [Finset.prod_subset hsub (fun x _ hx => by
    have h0 : (1 + q).factorization x = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hx
    rw [h0, pow_zero])] at hprodm
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at hprodm
  rw [Nat.factorization_def (1 + q) Nat.prime_two, Nat.factorization_def (1 + q) Nat.prime_three,
    Nat.factorization_def (1 + q) Nat.prime_five,
    Nat.factorization_def (1 + q) (by norm_num : Nat.Prime 7),
    Nat.factorization_def (1 + q) (by norm_num : Nat.Prime 11)] at hprodm
  exact hprodm.symm.trans (by ring)

end OMA.P_Erdos1052_terminalsmooth

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos1052_terminalsmooth.step
