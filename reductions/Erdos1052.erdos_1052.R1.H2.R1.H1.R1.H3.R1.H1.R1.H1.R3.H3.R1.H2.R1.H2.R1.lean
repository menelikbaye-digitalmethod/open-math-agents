import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H2.R1.H2
-- Credit: @25wrt2wrbr-max
-- The roughness hypothesis is an or. One side is a high power of two in the
-- binary exponent. The other side is a large odd prime factor of that exponent.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R1
open Finset

def H1 : Prop := ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i+1)+1) →
    ∀ r ∈ S, B+W < n.factorization r →
      A < (n.factorization 2).factorization 2 →
      A < (n.factorization r).factorization 2 →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ A

def H2 : Prop := ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i+1)+1) →
    ∀ r ∈ S, B+W < n.factorization r →
      (∃ l ∈ (n.factorization 2).primeFactors, l ≠ 2 ∧ A < l) →
      A < (n.factorization r).factorization 2 →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1.H2 := by
  intro highTwo highOdd q B W
  obtain ⟨A, hA⟩ := highTwo q B W
  obtain ⟨C, hC⟩ := highOdd q B W
  refine ⟨max A C, ?_⟩
  intro n hn S hS h3 hq hq3 table hB P0 hW f k hmem hedge r hr hlarge hrough hv
  rcases hrough with hpow | ⟨l, hl, hl2, hlK⟩
  · exact (hA n hn S hS h3 hq hq3 table hB hW f k hmem hedge r hr hlarge
      (lt_of_le_of_lt (le_max_left A C) hpow)
      (lt_of_le_of_lt (le_max_left A C) hv)).trans (le_max_left A C)
  · exact (hC n hn S hS h3 hq hq3 table hB hW f k hmem hedge r hr hlarge
      ⟨l, hl, hl2, lt_of_le_of_lt (le_max_right A C) hlK⟩
      (lt_of_le_of_lt (le_max_right A C) hv)).trans (le_max_right A C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R1
