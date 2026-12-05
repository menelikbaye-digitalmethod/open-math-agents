import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R3.H2
-- Credit: @muhuuh

/-!
Close the simple odd primes `p ≡ 2 (mod 3)` by a 3-adic count (odd exponent case).

In the exponent-seven kernel the unitary-perfect identity reads
`(2^a + 1) * (1 + 3^7) * ∏ (p + 1) = 2^(a + 1) * 3^7 * ∏ p` over the simple odd primes
`p ≠ 3`. For odd `a`, `3 ∣ 2^a + 1`, and every `p ≡ 2 (mod 3)` puts another factor `3` into
`p + 1`, while the right side has exactly seven factors `3`. So at most six simple primes are
`≡ 2 (mod 3)` (`H1`), and the cardinality bound only has to be proved for the simple primes
`p ≡ 1 (mod 3)` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- 3-adic budget of the exponent-seven balance equation for odd `a`: at most six of the primes
are `≡ 2 (mod 3)`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a % 2 = 1 → (∀ p ∈ P, p.Prime ∧ p ≠ 3) →
    (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 2187 * ∏ p ∈ P, p →
    (P.filter (fun p => p % 3 = 2)).card ≤ 6

/-- The odd-exponent cardinality bound, only for the simple odd primes `p ≡ 1 (mod 3)`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → padicValNat 2 n % 2 = 1 →
    (((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3.H2 := by
  rintro budget ⟨K, hK⟩
  refine ⟨K + 6, ?_⟩
  intro n perfect kernel seven large sieve few no1291 odd
  have hn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun h =>
      h3 ((kernel p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  obtain ⟨hpr, balance⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at balance
  have heqP : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp [and_comm]
  rw [heqP] at hpr balance
  have balNat : (2 ^ n.factorization 2 + 1) * 2188 *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 2187 * (∏ p ∈ (n.primeFactors.erase 2).erase 3, p) := by
    exact balance
  have hP3 : ∀ p ∈ (n.primeFactors.erase 2).erase 3, p.Prime ∧ p ≠ 3 :=
    fun p hp => ⟨(hpr p hp).1, Finset.ne_of_mem_erase hp⟩
  have hodd : n.factorization 2 % 2 = 1 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact odd
  have htwo := budget _ _ hodd hP3 balNat
  have hone := hK n perfect kernel seven large sieve few no1291 odd
  have hcover : (n.primeFactors.erase 2).erase 3 ⊆
      ((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 2) ∪
        ((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 1) := by
    intro p hpP
    obtain ⟨hprime, hne3⟩ := hP3 p hpP
    have h0 : p % 3 ≠ 0 := by
      intro h0
      exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases (by omega : p % 3 = 2 ∨ p % 3 = 1) with h | h
    · exact Or.inl ⟨hpP, h⟩
    · exact Or.inr ⟨hpP, h⟩
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1
