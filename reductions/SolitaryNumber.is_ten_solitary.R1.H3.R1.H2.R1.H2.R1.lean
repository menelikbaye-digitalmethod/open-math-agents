import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1

/-! Divide the odd-square branch at seven distinct primes. -/

-- Reduction of SolitaryNumber.is_ten_solitary.R1.H3.R1.H2.R1.H2.
-- Credit: @alexbesp18
-- The six-prime exclusion is known from Chatterjee, Mandal, and Mandal,
-- On the Friendly Number of 10 (https://arxiv.org/abs/2404.00624).
namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Exclude odd-square candidates with at most six distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → n.primeFactors.card ≤ 6 → σ 1 n * 10 ≠ 18 * n

/-- The remaining case with at least seven distinct prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 7 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 → p ∣ σ 1 (m / p ^ m.factorization p)) →
    σ 1 m * 10 ≠ 18 * m

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1.H2 := by
  intro small remaining m odd square _ congruences
  by_cases h : m.primeFactors.card ≤ 6
  · exact small m odd square h
  · exact remaining m odd square (by omega) congruences

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1
