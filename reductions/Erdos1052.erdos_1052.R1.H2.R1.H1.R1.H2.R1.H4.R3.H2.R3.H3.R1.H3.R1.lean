import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
import Mathlib

/-!
# Five simple primes forced by a fixed supplier of 5 and 7

The parent is #74738. The extraction isolates a necessary divisor set for
large binary exponents in its 139 branch. The remaining estimate retains
the original hypotheses and the five forced divisors. The finite transfer
uses the type of supplier forest in Graham's squarefree work and its
formalization in the R1.H2.R1.H1.R1 ancestor. The 271 results in #59549
and #62601 concern a different set of small primes containing 11.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1
/-- Five forced simple primes once the binary exponent reaches twenty. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → 139 ∣ n → 20 ≤ padicValNat 2 n →
    ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n

/-- Remaining exponent bound with all five additional simple primes present. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    139 ∣ n →
    (∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1.H3 := by
  intro force restricted
  obtain ⟨A,hA⟩ := restricted
  refine ⟨max A 20,?_⟩
  intro n hn hs h5 he h3 h5e ha h139
  by_cases h20 : 20 ≤ padicValNat 2 n
  · exact (hA n hn hs h5 he h3 h5e ha h139 (force n hn hs h5 he h139 h20)).trans (le_max_left ..)
  · exact (by omega : padicValNat 2 n ≤ 20).trans (le_max_right ..)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1
