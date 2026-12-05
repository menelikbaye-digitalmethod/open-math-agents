import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3
-- Credit: @gitprivclaude
-- The hypothesis is word for word the hypothesis of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.H1; the proof below is taken from
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.H1.lean (no author named in that file).
-- Engine: prod_eq_two_mul from the merged reduction Erdos1052.erdos_1052.R1 (reached through the import chain).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3.H1 := by
  intro n hn
  have hdvd : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ∣ 2 * n := by
    intro q hq
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hq
  have hmem : ∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 := by
    intro q hq r hr hr2 hrd
    have h2n : r ∣ 2 * n := dvd_trans hrd (hdvd q hq)
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp h2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    exact Finset.mem_erase.mpr
      ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, (Nat.mem_primeFactors.mp hq).2.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1
    have h := hdvd p (Finset.mem_of_mem_erase hp)
    rw [hp1, pow_one, add_comm] at h
    exact h
  · intro p hp hp1 r hr hr2 hrd
    apply hmem p (Finset.mem_of_mem_erase hp) r hr hr2
    rw [hp1, pow_one, add_comm]
    exact hrd
  · intro q hq r hr hr2 hrd
    exact hmem q (Finset.mem_of_mem_erase hq) r hr hr2 hrd
