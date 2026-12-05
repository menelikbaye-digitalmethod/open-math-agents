import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1

-- Problem: Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H2 := by
  intro n _hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _hS4 hbal q hq
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_ne1 : n.factorization q ≠ 1 := (Finset.mem_filter.mp hq).2.2
  have hq_pos : 1 ≤ n.factorization q := by
    have : n.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq_mem
    omega
  refine ⟨by omega, ?_⟩
  have hq_dvd_rhs : q ^ n.factorization q ∣
      2 ^ (n.factorization 2 + 1) * (∏ r ∈ R, r ^ n.factorization r) * (∏ p ∈ S, p) := by
    have h2 : q ^ n.factorization q ∣ ∏ r ∈ R, r ^ n.factorization r :=
      Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  rw [← hbal] at hq_dvd_rhs
  have hsplit : (1 + 2 ^ n.factorization 2) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
      (1 + q ^ n.factorization q) *
      ((1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
    rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq]
    ring
  rw [hsplit] at hq_dvd_rhs
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    rw [add_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  exact hcop.dvd_of_dvd_mul_left hq_dvd_rhs
