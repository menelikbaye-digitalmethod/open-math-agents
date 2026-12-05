import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# `e(3) ≡ 2 (mod 4)` family split by repeated-prime set size

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2` by how many primes besides `2`
occur with exponent at least two in `n` (the active set `S`). Each branch keeps the same
`d ∈ [6, 10, 14, 22, 26, 34, 38]` residue package but assumes a fixed cardinality of `S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → S.card = 2 →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    (∃ d ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 6 → 73 ∣ n) ∧ (d = 10 → 5 ∈ S ∧ 1181 ∣ n) ∧ (d = 14 → 29 ∣ n) ∧
      (d = 22 → 5501 ∣ n ∧ ∀ q ∈ ([3, 5, 7, 13, 17, 19] : List ℕ), ¬ q ∣ n.factorization 3) ∧
      (d = 26 → 53 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → S.card = 3 →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    (∃ d ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 6 → 73 ∣ n) ∧ (d = 10 → 5 ∈ S ∧ 1181 ∣ n) ∧ (d = 14 → 29 ∣ n) ∧
      (d = 22 → 5501 ∣ n ∧ ∀ q ∈ ([3, 5, 7, 13, 17, 19] : List ℕ), ¬ q ∣ n.factorization 3) ∧
      (d = 26 → 53 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 4 ≤ S.card →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    (∃ d ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 6 → 73 ∣ n) ∧ (d = 10 → 5 ∈ S ∧ 1181 ∣ n) ∧ (d = 14 → 29 ∣ n) ∧
      (d = 22 → 5501 ∣ n ∧ ∀ q ∈ ([3, 5, 7, 13, 17, 19] : List ℕ), ¬ q ∣ n.factorization 3) ∧
      (d = 26 → 53 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem card_ge_two (c : ℕ) (h : 2 ≤ c) : c = 2 ∨ c = 3 ∨ 4 ≤ c := by
  by_cases hc2 : c = 2
  · exact Or.inl hc2
  · have h3c : 3 ≤ c := by omega
    by_cases hc3 : c = 3
    · exact Or.inr (Or.inl hc3)
    · exact Or.inr (Or.inr (by omega))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨max (max K1 K2) K3, fun n h S hS h3S hcard hm4 h5n hex hsrc => ?_⟩
  rcases card_ge_two S.card hcard with hc2 | hc3 | hc4
  · exact (h1 n h S hS h3S hc2 hm4 h5n hex hsrc).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h2 n h S hS h3S hc3 hm4 h5n hex hsrc).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h3 n h S hS h3S hc4 hm4 h5n hex hsrc).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1