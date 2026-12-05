import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Subbarao-Warren Structural Decomposition for `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2`

Splits `OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H2` into four load-bearing components:
- `H1`: Unitary divisor multiplicative identity `σ*(n) = 2n`.
- `H2`: Subbarao-Warren parity (`2 ∣ n`), odd-part divisibility `(1 + 2^v_2(n)) ∣ ordCompl[2] n`,
  and exact 2-adic valuation conservation across odd prime factors.
- `H3`: Subbarao-Warren mod-4 & mod-3 valuation bounds and complete classification of `v_2(n) ≤ 2`
  (`n ∈ {6, 60, 90}`).
- `H4`: The remaining open core strengthened with these structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3

open scoped Classical

/-- Multiplicative unitary-divisor sum identity `σ*(n) = 2n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Subbarao-Warren parity, odd-part divisibility by `1 + 2 ^ v_2(n)`, and exact 2-adic
valuation conservation across odd prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ∈ n.primeFactors ∧
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n ∧
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1

/-- Subbarao-Warren mod-4 and mod-3 valuation bounds and complete classification for `v_2(n) ≤ 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ∈ n.primeFactors →
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card +
        (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 ∧
    (n.factorization 2 ≤ 2 → n = 6 ∨ n = 60 ∨ n = 90)

/-- Open core strengthened with unitary-divisor, 2-adic, mod-4, mod-3, and small-`v_2` invariants. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card →
    3 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card +
        (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

lemma primeFactors_card_le_three_of_mem_small {n : ℕ} (h : n = 6 ∨ n = 60 ∨ n = 90) :
    n.primeFactors.card ≤ 3 := by
  have hsub : n.primeFactors ⊆ {2, 3, 5} := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases h with rfl | rfl | rfl
    · have h1 : p ∣ 2 * 3 := hp_dvd
      rcases hp_prime.dvd_mul.mp h1 with h2 | h3
      · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2]
      · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3]
    · have h1 : p ∣ 2 * 2 * 3 * 5 := hp_dvd
      rcases hp_prime.dvd_mul.mp h1 with h2 | h5
      · rcases hp_prime.dvd_mul.mp h2 with h3 | h3
        · rcases hp_prime.dvd_mul.mp h3 with h4 | h4
          · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h4]
          · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h4]
        · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_five).mp h5]
    · have h1 : p ∣ 2 * 3 * 3 * 5 := hp_dvd
      rcases hp_prime.dvd_mul.mp h1 with h2 | h5
      · rcases hp_prime.dvd_mul.mp h2 with h3 | h3
        · rcases hp_prime.dvd_mul.mp h3 with h4 | h4
          · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h4]
          · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h4]
        · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_five).mp h5]
  calc n.primeFactors.card ≤ ({2, 3, 5} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := by decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H2 := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨A, htmp⟩ := h4
  refine ⟨A, ?_⟩
  intro n hn hcard
  have hprod := h1 n hn
  obtain ⟨h2mem, hdvd, hsum2⟩ := h2 n hn hprod
  obtain ⟨hmod4, hmod3, hsmall⟩ := h3 n hn hprod h2mem hdvd hsum2
  have hv2 : 3 ≤ n.factorization 2 := by
    by_contra hlt
    have hle2 : n.factorization 2 ≤ 2 := by omega
    have hle3 := primeFactors_card_le_three_of_mem_small (hsmall hle2)
    omega
  exact (htmp) n hn hcard hv2 hprod hdvd hsum2 hmod4 hmod3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3
