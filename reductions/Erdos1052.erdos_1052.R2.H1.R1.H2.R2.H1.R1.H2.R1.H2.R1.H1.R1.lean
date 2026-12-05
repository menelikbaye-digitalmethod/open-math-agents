import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# 2-Adic Valuation Budget, Subbarao-Warren Cross-Divisibility, and Rational Abundancy for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1`

Decomposes `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1` into three proved structural theorems (`H1`, `H2`, `H3`) on unitary
perfect numbers and the strengthened residual core `H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 ≤ n.factorization 2 ∧ (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = n.factorization 2 + 1 ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1)

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧ 1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q))

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧ (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p), (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3)

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 ≤ n.factorization 2 ∧ (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = n.factorization 2 + 1 ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
    (∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧ 1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)) →
    ((∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧ (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p), (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3) →

    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let U := ∏r∈n.primeFactors \ S,(1+r^n.factorization r)
    4≤S.card → 3^2∣n →
    (n.primeFactors.filter (fun q => 7≤q ∧ ¬q∣U ∧ 6*q-1∈S ∧
      (((q%30=7 ∨ q%30=19) ∧ 2*q-1∈S) ∨ ((q%30=17 ∨ q%30=23) ∧ 4*q-1∈S)))).card≤K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hX⟩ := h4
  exact ⟨K, fun n hn => hX n hn (h1 n hn) (h2 n hn) (h3 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
