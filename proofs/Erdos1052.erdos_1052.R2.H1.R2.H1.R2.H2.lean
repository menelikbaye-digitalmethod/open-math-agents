import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H2

1. From `2 ≤ n.factorization q` for `q ∈ R`, `(∏ q ∈ R, q) ^ 2 = ∏ q ∈ R, q ^ 2` divides
   `∏ q ∈ R, q ^ n.factorization q`, hence divides the left-hand side of the balance equation.
2. Coprimality of `q ^ e_q` with `1 + q ^ e_q` yields `q ^ 2 ∣ q ^ e_q ∣` remaining shifted factors.
3. Applying `support_bound` from `OMA.R_Erdos1052_erdos_1052_R2` bounds every `p ∈ S` by
   `(1 + 2 ^ a) * ∏ q ∈ R, (1 + q ^ e_q)`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R2H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H2 := by
  intro n _
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ he2 hbal
  have hrad : (∏ q ∈ R, q) ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) := by
    rw [hbal, ← Finset.prod_pow]
    have hdvd : ∏ q ∈ R, q ^ 2 ∣ ∏ q ∈ R, q ^ n.factorization q :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (he2 q hq)
    exact (hdvd.mul_left _).mul_right _
  have hq2 : ∀ q ∈ R, q ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) := by
    intro q hq
    have hqdvd : q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) := by
      rw [hbal]
      exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
    rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
    have hrearr : (1 + 2 ^ n.factorization 2) *
        ((1 + q ^ n.factorization q) * ∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
        (1 + q ^ n.factorization q) *
        ((1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
      ring
    rw [hrearr] at hqdvd
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
    exact (pow_dvd_pow q (he2 q hq)).trans (hcop.dvd_of_dvd_mul_left hqdvd)
  have hSbd : ∀ p ∈ S, p ≤ (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) := by
    have hu0 : 0 < (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) :=
      Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by omega)
    have hsprops : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hsub := support_bound hu0 hsprops hbal
    exact fun p hp => (Finset.mem_Icc.mp (hsub hp)).2
  exact ⟨hrad, hq2, hSbd⟩

end ProofR2H1R2H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H2 :=
  ProofR2H1R2H1R2H2.h2
