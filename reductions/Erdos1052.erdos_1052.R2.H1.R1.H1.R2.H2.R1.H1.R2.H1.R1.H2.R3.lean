import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Simple Half-Successor Divisibility, Squared-Radical Ratio, and Unique Completion for `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2`

Decomposes `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H2` into three proved structural theorems (`H1`, `H2`, `H3`) on unitary
perfect numbers and the strengthened residual core `H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), 3 ≤ p ∧ (p + 1) / 2 ∣ n ∧ 1 + p ∣ 2 * (n / p))

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q) ^ 2 ≤ (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) ∧ (2 * ((2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q : ℕ) : ℚ)) / (((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) : ℕ) : ℚ) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹))

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) → ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) * (∏ p ∈ T, (1 + p)) = (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q)) * (∏ p ∈ T, p) → T = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))

def H4 : Prop :=
  ∀ s : ℕ, ∃ h : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), 3 ≤ p ∧ (p + 1) / 2 ∣ n ∧ 1 + p ∣ 2 * (n / p)) →
    ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q) ^ 2 ≤ (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) ∧ (2 * ((2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q : ℕ) : ℚ)) / (((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) : ℕ) : ℚ) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) → ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) * (∏ p ∈ T, (1 + p)) = (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q)) * (∏ p ∈ T, p) → T = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →

    let a := n.factorization 2
    0 < a → a.factorization 2 = s → ∀ p ∈ (2^(2^s)+1).primeFactors,
      let j := min h (a.factorization p)
      let u := p^j * ordCompl[p] a
      let T := (2^a+1)/((2^u+1)*p^(a.factorization p-j))
      (∏ r ∈ T.primeFactors, r)^2 ∣ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 s
  obtain ⟨h, hX⟩ := h4 s
  exact ⟨h, fun n hn => hX n hn (h1 n hn) (h2 n hn) (h3 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3
