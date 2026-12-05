import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n) with hSdef
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    simp only [hSdef, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp2, hpSq⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, hp2, hpSq⟩
    · rintro ⟨hp, hp2, hpSq⟩
      refine ⟨?_, hp2, hpSq⟩
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by norm_num)).trans hpSq, hn0⟩
  have hbranch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3
  have h125 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound hn hS h3
  have heven : padicValNat 2 n % 2 = 0 := hbranch.1
  refine ⟨?_, by omega, ?_⟩
  · exact ⟨padicValNat 2 n / 2, by omega⟩
  · intro p hp _hp2
    have hdiv : (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    have hqn : p ^ n.factorization p ∣ n := by
      have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
      rwa [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0] at hd
    rcases (by omega : p ^ n.factorization p % 3 = 0 ∨ p ^ n.factorization p % 3 = 1 ∨
        p ^ n.factorization p % 3 = 2) with h0 | h1 | h2
    · exfalso
      exact h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
    · exact h1
    · exfalso
      have h31 : 3 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
      have h32n : 3 ∣ 2 * n := h31.trans hdiv
      exact h3 ((by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left h32n)
