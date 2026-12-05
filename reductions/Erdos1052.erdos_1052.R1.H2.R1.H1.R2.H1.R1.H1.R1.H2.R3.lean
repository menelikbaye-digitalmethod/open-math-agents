import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card +
      (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    0 < n.factorization 2 → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card + (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    ((n.gcd d).primeFactors.filter (fun p =>
      p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 hcore
  obtain ⟨K, hk0⟩ := hcore
  refine ⟨K, ?_⟩
  intro n hn
  obtain ⟨ha1, ha2⟩ := h1 n hn
  obtain ⟨hb1, hb2⟩ := h2 n hn
  exact hk0 n hn ha1 ha2 hb1 hb2 (h3 n hn)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3
