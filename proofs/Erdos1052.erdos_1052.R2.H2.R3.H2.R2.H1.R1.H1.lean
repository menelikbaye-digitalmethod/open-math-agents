import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H1

Factor `u = σ*(2 ^ a * c) = (2 ^ a + 1) * σ*(c)` using `Odd c`, then cancel `2 ^ (a + 1)` by
coprimality with the odd integer `2 ^ a + 1`.

Credit: @DPS0340
-/

namespace ProofR2H2R3H2R2H1R1H1

private lemma sigma_two_pow {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H1 := by
  intro c a hc ha5 S
  dsimp only
  intro hbal
  have hu := sigma_two_pow (by omega : 0 < a) hc
  refine ⟨hu, ?_⟩
  have hdvd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h1 : 2 ^ a + 1 ∣ ((2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) *
        (∏ p ∈ S, (1 + p)) := (dvd_mul_right _ _).mul_right _
    rw [← hu, hbal] at h1
    have hrearr : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]; ring
    rwa [hrearr] at h1
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd

end ProofR2H2R3H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H1 :=
  ProofR2H2R3H2R2H1R1H1.h1
