import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

/-!
# 2-Adic Valuation Budget Decomposition for `Erdos1052.erdos_1052.R1.H2.R3.H2`

We decompose the odd-prime cardinality bound `OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2`
via the exact 2-adic valuation budget of the unitary balance equation:

1. `H1`: every odd prime power `p^e` with `Even e ∨ p % 4 = 1` contributes
   `(1 + p^e).factorization 2 = 1`.
2. `H2`: taking `.factorization 2` across `(1 + 2^a) ∏ (1 + p^{e_p}) = 2^{a+1} ∏ p^{e_p}`
   yields the exact additive identity `∑_{p ∈ P} (1 + p^{e_p}).factorization 2 = a + 1`.
3. `H3`: uniform boundedness of `|n.primeFactors.erase 2|` given the 2-adic unit-cost
   law and additive 2-adic budget equation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

open Finset
open scoped BigOperators

/-- Unit 2-adic valuation of `1 + p^e` when `e` is even or `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Additive 2-adic valuation budget across the odd prime factors. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    1 ≤ a → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
    ∑ p ∈ P, (1 + p ^ e p).factorization 2 = a + 1

/-- Odd-prime count bound equipped with the 2-adic valuation budget and unit-valuation law. -/
def H3 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card ≤ K

lemma odd_prime_mem_erase_two {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    p.Prime ∧ p ≠ 2 :=
  ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3 h1
  refine ⟨K, fun n hn ha hrep hbal => ?_⟩
  have hsum := h2 (padicValNat 2 n) (n.primeFactors.erase 2) n.factorization ha
    (fun p hp => odd_prime_mem_erase_two hp) hbal
  exact hK n hn ha hrep hbal hsum

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
