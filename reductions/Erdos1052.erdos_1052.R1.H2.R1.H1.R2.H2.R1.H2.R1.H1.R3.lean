import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    1 ≤ n.factorization 2 ∧ S ⊆ n.primeFactors.erase 2 ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1

def H2 : Prop :=
  ∀ n p i : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    p ∈ S → n.factorization p = 2 → 31 ≤ p → p % 15 = 1 →
    (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1; q ∈ n.primeFactors ∧ q ∉ S) →
    (1 + p ^ 2).factorization 2 = 1 ∧ (1 + p ^ 2) % 3 = 2 ∧ (1 + p ^ 2) % 5 = 2 ∧
    i + 1 ≤ (n.primeFactors.erase 2).card ∧
    (∀ j ≤ i, n.factorization (2 ^ (j + 1) * (p - 1) + 1) = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

def H4 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → n.factorization p = 2 → 31 ≤ p → p % 15 = 1 → ∀ i : ℕ,
      i < p - 2 →
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1; q ∈ n.primeFactors ∧ q ∉ S) →
      1 ≤ n.factorization 2 →
      (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter (fun r => r % 4 = 3 ∧ Odd (n.factorization r))).card ≤
        n.factorization 2 + 1 →
      (1 + p ^ 2).factorization 2 = 1 → (1 + p ^ 2) % 3 = 2 → (1 + p ^ 2) % 5 = 2 →
      i + 1 ≤ (n.primeFactors.erase 2).card →
      (∀ j ≤ i, n.factorization (2 ^ (j + 1) * (p - 1) + 1) = 1) →
      (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
        2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
      (((n.primeFactors.erase 2).filter (fun r => r % 3 = 2 ∧ Odd (n.factorization r))).card +
        (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
      i ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 K z
  obtain ⟨B, hB⟩ := h4 K z
  refine ⟨B, ?_⟩
  intro n hn hnsq S hS hbad hK hzS p hpS hpz hfp2 hp31 hp15 i hi hchain
  have hS2 : 2 ≤ S.card := by
    have hsub : ({p, z} : Finset ℕ) ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpS
      · rw [Finset.mem_singleton.mp hx']; exact hzS
    have hc : ({p, z} : Finset ℕ).card = 2 := Finset.card_pair hpz
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨ha1, _, _, hcard4⟩ := h1 n hn S hS hS2
  obtain ⟨hv2p, hp23, hp25, hil, hq1⟩ := h2 n p i hn S hS hpS hfp2 hp31 hp15 hchain
  obtain ⟨hferm, hmod3⟩ := h3 n hn ha1
  exact hB n hn hnsq S hS hbad hK hzS p hpS hpz hfp2 hp31 hp15 i hi hchain ha1 hcard4 hv2p hp23 hp25 hil hq1 hferm hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3
