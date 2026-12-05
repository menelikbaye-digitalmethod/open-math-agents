import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3
import Mathlib

namespace A6Fermat

theorem odd_part_dvd (n : ℕ) (h1 : 1 ≤ n.factorization 2)
    (hp : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h1
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hp]
    exact Finset.dvd_prod_of_mem _ h2mem
  set a := n.factorization 2 with ha
  have hsplit : n = 2 ^ a * (n / 2 ^ a) := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2).mp h
    omega
  have hcop2 : Nat.Coprime (2 ^ a + 1) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := hcop2.pow_right _
  have hd2 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    have e : 2 ^ (a + 1) * (n / 2 ^ a) = 2 * n := by
      conv_rhs => rw [hsplit]
      ring
    rw [e, add_comm]
    exact hdvd
  exact hcop.dvd_of_dvd_mul_left hd2

end A6Fermat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n h1 hp
  exact A6Fermat.odd_part_dvd n h1 hp
