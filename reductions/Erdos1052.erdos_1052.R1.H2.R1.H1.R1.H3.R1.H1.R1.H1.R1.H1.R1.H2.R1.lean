import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @John-A-McMahon
--
-- 3-way split of the 30 odd multiples k of 3 by their second prime factor:
--   H1: the 10 indices with 5 | k  (forcing 31 | n and 61 | n);
--   H2: the 5 indices with 7 | k, 5 not dividing k (forcing 7 in S, 43 | n, 547 | n);
--   H3: the 15 remaining indices (k = 9 p or k = 3 p q with p, q in {11, 13, 17, 23, 29, 31, 37}).
-- Each H is the target restricted to a sub-family; main takes K = max of the three bounds.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([45, 75, 105, 165, 195, 255, 345, 435, 465, 555] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([63, 273, 483, 609, 777] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([99, 117, 153, 207, 261, 279, 333, 429, 663, 759, 957, 1131, 1209, 1221,
      1443] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem list_split : ∀ k ∈ ([45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279,
    333, 345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221,
    1443] : List ℕ),
    k ∈ ([45, 75, 105, 165, 195, 255, 345, 435, 465, 555] : List ℕ) ∨
    k ∈ ([63, 273, 483, 609, 777] : List ℕ) ∨
    k ∈ ([99, 117, 153, 207, 261, 279, 333, 429, 663, 759, 957, 1131, 1209, 1221,
      1443] : List ℕ) := by
  decide

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨max K1 (max K2 K3), ?_⟩
  intro n hn S hS h3S hcard ⟨k, hk, hrest⟩ hmod h7 hsrc
  rcases list_split k hk with hA | hB | hC
  · exact (h1 n hn S hS h3S hcard ⟨k, hA, hrest⟩ hmod h7 hsrc).trans (le_max_left _ _)
  · exact (h2 n hn S hS h3S hcard ⟨k, hB, hrest⟩ hmod h7 hsrc).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn S hS h3S hcard ⟨k, hC, hrest⟩ hmod h7 hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
