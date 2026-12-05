import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R3

-- Reduction Erdos1052.erdos_1052.R9.H2.R3.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R3_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R9_H2_R3 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 5 ≤ padicValNat 2 n →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)).Nonempty →
    (∀ q ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
      3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      1 + q ∣ 1 + q ^ n.factorization q ∧ 1 + q ∣ 2 * n ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
      q < (1 + q ^ n.factorization q) / (1 + q) ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ padicValNat 2 n ∧
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q) →
    (let S₁ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
     let S₂ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
     ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S₁ ∧
       d * e = ∏ p ∈ S₂, p ^ n.factorization p ∧
       (1 + 2 ^ padicValNat 2 n) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
       ordCompl[2] (∏ p ∈ S₂, (1 + p ^ n.factorization p)) * ∏ q ∈ U, ordCompl[2] (1 + q) =
         e * ∏ q ∈ U, q) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    padicValNat 2 n ≤ A₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R3.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R9_H2_R3.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R9_H2_R3_H3_R1
