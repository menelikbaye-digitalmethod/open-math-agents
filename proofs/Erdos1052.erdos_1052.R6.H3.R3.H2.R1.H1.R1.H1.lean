import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H1_R1

-- The unitary divisor bijection lemmas come from the merged reduction R6.H3.R3.

theorem udiv_sum_eq_prod_one_add (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (OMA.R_Erdos1052_erdos_1052_R6_H3_R3.mem_udiv.mp hd).1 hn))
    (fun S hS => OMA.R_Erdos1052_erdos_1052_R6_H3_R3.ppart_mem_udiv hn
      (Finset.mem_powerset.mp hS))
    (fun d hd => (OMA.R_Erdos1052_erdos_1052_R6_H3_R3.eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => OMA.R_Erdos1052_erdos_1052_R6_H3_R3.primeFactors_ppart
      (Finset.mem_powerset.mp hS))
    (fun d hd => OMA.R_Erdos1052_erdos_1052_R6_H3_R3.eq_ppart_of_mem_udiv hd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_unitary_eq_two_mul hn⟩
  · rintro ⟨hpos, hprod⟩
    have hn : n ≠ 0 := hpos.ne'
    have h1 := udiv_sum_eq_prod_one_add n hn
    rw [← Finset.sum_erase_add _ _ (OMA.R_Erdos1052_erdos_1052_R6_H3_R3.self_mem_udiv hn),
      ← OMA.R_Erdos1052_erdos_1052_R6_H3_R3.proper_eq_erase, hprod] at h1
    refine ⟨?_, hpos⟩
    omega
