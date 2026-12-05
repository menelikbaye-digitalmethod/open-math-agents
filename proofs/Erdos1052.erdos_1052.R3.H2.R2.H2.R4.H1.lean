import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R4
-- Credit: @Timochouk
-- If n were odd, every factor 1 + p^e of the balance product (ucnt1052_formula of
-- Erdos1052.erdos_1052.R3.H2.R2) would be even, so 2^ω(n) ∣ 2n with n odd forces ω(n) ≤ 1;
-- ω(n) = 0 gives 1 = 2n and ω(n) = 1 gives 1 + n = 2n, i.e. n = 1, which has no prime factor.

namespace OMA.Timo1052Even

theorem main_lemma (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) : n % 2 = 0 := by
  by_contra hodd
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n h
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun h2 => by
      have := h2.trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hp1 : p % 2 = 1 := by omega
    have : p ^ n.factorization p % 2 = 1 := by
      simp [Nat.pow_mod, hp1]
    omega
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  rcases Nat.lt_or_ge n.primeFactors.card 2 with hc | hc
  · rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      rw [hp, Finset.prod_singleton] at hprod hself
      rw [hself] at hprod
      have h1n : n = 1 := by omega
      rw [h1n, Nat.primeFactors_one] at hp
      exact (Finset.singleton_ne_empty p) hp.symm
  · have h4 : 4 ∣ 2 * n := by
      have := (pow_dvd_pow 2 hc).trans hdvd
      simpa using this
    omega

end OMA.Timo1052Even

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4.H1 :=
  OMA.Timo1052Even.main_lemma

-- Re-run after the reduction merged upstream.
