import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# 2-Adic Valuation Budget, Subbarao-Warren Cross-Divisibility, and Rational Abundancy for `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2`

Decomposes `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H2` into three proved structural theorems (`H1`, `H2`, `H3`) on unitary
perfect numbers and the strengthened residual core `H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2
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
  ∀ s : ℕ, ∃ h : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 ≤ n.factorization 2 ∧ (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = n.factorization 2 + 1 ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
    (∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧ 1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)) →
    ((∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧ (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p), (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3) →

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

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
