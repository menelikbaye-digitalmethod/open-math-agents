import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Fermat Seed Embedding, Mod-4 Parity Surplus, and Odd-Powerful Core Interval for `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1`

Decomposes `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H1` into three proved structural theorems (`H1`, `H2`, `H3`) on unitary
perfect numbers and the strengthened residual core `H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 ∧ ∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors.erase 2)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) ∧ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => p % 4 = 3)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ n.factorization 2 + 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (Odd (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) ∧ ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) = (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q)) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) ∧ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ Finset.Icc 3 ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))))

def H4 : Prop :=
  ∃ S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 ∧ ∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors.erase 2) →
    ((∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) ∧ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => p % 4 = 3)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ n.factorization 2 + 1) →
    (Odd (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) ∧ ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) = (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q)) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) ∧ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ Finset.Icc 3 ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)))) →

    let a := n.factorization 2
    0 < a → S ≤ a.factorization 2 → ∀ p ∈ (2^(2^a.factorization 2)+1).primeFactors,
      let u := ordCompl[p] a
      let T := (2^a+1)/((2^u+1)*p^(a.factorization p))
      (∏ r ∈ T.primeFactors, r)^2 ∣ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨S, hX⟩ := h4
  exact ⟨S, fun n hn => hX n hn (h1 n hn) (h2 n hn) (h3 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2
