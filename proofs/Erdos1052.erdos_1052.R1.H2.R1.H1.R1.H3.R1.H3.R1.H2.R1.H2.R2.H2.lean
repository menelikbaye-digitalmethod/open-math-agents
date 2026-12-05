import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2
import Mathlib

namespace E1052P52642H2

lemma prod_primes_dvd {M : Finset ℕ} {N : ℕ} (hprime : ∀ q ∈ M, q.Prime)
    (hdvd : ∀ q ∈ M, q ∣ N) : (∏ q ∈ M, q) ∣ N := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert q M hq ih =>
    rw [Finset.prod_insert hq]
    have hqp := hprime q (Finset.mem_insert_self q M)
    have hcop : Nat.Coprime q (∏ s ∈ M, s) :=
      Nat.coprime_prod_right_iff.mpr fun s hs =>
        (Nat.coprime_primes hqp (hprime s (Finset.mem_insert_of_mem hs))).mpr
          (fun heq => hq (heq ▸ hs))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q M))
      (ih (fun s hs => hprime s (Finset.mem_insert_of_mem hs))
        (fun s hs => hdvd s (Finset.mem_insert_of_mem hs)))

end E1052P52642H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro B A n _ S _ _ _ _ _ _ _ _ ha
  have hdvd :
      (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
        n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ∣
      2 ^ padicValNat 2 n + 1 := by
    refine E1052P52642H2.prod_primes_dvd ?_ ?_
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hle1 :
      (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
        n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
      2 ^ padicValNat 2 n + 1 :=
    Nat.le_of_dvd (by positivity) hdvd
  have hle2 : 2 ^ padicValNat 2 n + 1 ≤ 2 ^ A + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ha) 1
  have hle3 : 2 ^ A + 1 ≤ (2 ^ A + 1) * 2 ^ (padicValNat 2 n / 2) :=
    Nat.le_mul_of_pos_right (2 ^ A + 1) (Nat.two_pow_pos _)
  exact (hle1.trans hle2).trans hle3
