import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
import Mathlib

/-!
# Squarefree and non-squarefree odd-part split for unitary perfect prime-factor count

Using the Euler product identity supplied as the first premise of the target step, every odd
prime factor p of a unitary perfect number n contributes at least one factor of 2 to 1 + p ^ e,
so (n.primeFactors.erase 2).card <= n.factorization 2 + 1 and hence n.primeFactors.card <=
n.factorization 2 + 2.

Bounding the number of distinct prime factors therefore reduces to bounding the 2-adic valuation
n.factorization 2 across two complementary arithmetic regimes on the odd part n / 2 ^ v2(n):
H1 covers unitary perfect numbers with squarefree odd part, and H2 covers those with
non-squarefree odd part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H3 := by
  intro hsq hnsq hprod _
  obtain ⟨A₁, hA₁⟩ := hsq
  obtain ⟨A₂, hA₂⟩ := hnsq
  refine ⟨max A₁ A₂ + 2, fun n hn => ?_⟩
  obtain ⟨hpos, hmul⟩ := hprod n hn
  have hn0 : n ≠ 0 := hpos.ne'
  have h2dvd_each : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ (1 + p ^ n.factorization p) := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp_ne2, hp_pf⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_odd : Odd (p ^ n.factorization p) := (hp_prime.odd_of_ne_two hp_ne2).pow
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hpow_dvd_sub : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
  have hsub_dvd : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have hpow_dvd_2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hmul]
    exact dvd_trans hpow_dvd_sub hsub_dvd
  have hle_fac2n : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd_2n
  have hfac2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have herase_le : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    omega
  have hcard_le : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    have hpred := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  have hv2_le : n.factorization 2 ≤ max A₁ A₂ := by
    by_cases h : Squarefree (n / 2 ^ n.factorization 2)
    · exact le_trans (hA₁ n hn h) (le_max_left A₁ A₂)
    · exact le_trans (hA₂ n hn h) (le_max_right A₁ A₂)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3
