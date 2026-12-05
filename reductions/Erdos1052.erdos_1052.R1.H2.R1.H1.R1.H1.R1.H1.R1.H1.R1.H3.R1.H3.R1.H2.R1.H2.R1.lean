import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1

The step: case `367 ∣ n`, `¬ 5503 ∣ n` of the `2 ^ 44 ∣ a` leaf (reduction `...R1.H3.R1.H3.R1.H2.R1`). Its even-`a`
frontier search (141538 nodes) is too long for one file, so this splits further on the Mersenne primes
`131071 = 2 ^ 17 - 1` and `524287 = 2 ^ 19 - 1`; the four cases have 78484, 44243, 41763 and 25772 nodes. The method is
described in the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- H1: 131071 divides n, 524287 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → ¬ 5503 ∣ n → 131071 ∣ n → 524287 ∣ n →
      padicValNat 2 n ≤ A

-- H2: 131071 divides n, 524287 does not divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → ¬ 5503 ∣ n → 131071 ∣ n → ¬ 524287 ∣ n →
      padicValNat 2 n ≤ A

-- H3: 131071 does not divide n, 524287 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → ¬ 5503 ∣ n → ¬ 131071 ∣ n → 524287 ∣ n →
      padicValNat 2 n ≤ A

-- H4: 131071 does not divide n, 524287 does not divide n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → ¬ 5503 ∣ n → ¬ 131071 ∣ n → ¬ 524287 ∣ n →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hS he hd hx c367 c5503 => ?_⟩
  by_cases c1 : 131071 ∣ n
  · by_cases c2 : 524287 ∣ n
    · exact (h1 n h hS he hd hx c367 c5503 c1 c2).trans (le_max_of_le_left (le_max_left _ _))
    · exact (h2 n h hS he hd hx c367 c5503 c1 c2).trans (le_max_of_le_left (le_max_right _ _))
  · by_cases c3 : 524287 ∣ n
    · exact (h3 n h hS he hd hx c367 c5503 c1 c3).trans (le_max_of_le_right (le_max_left _ _))
    · exact (h4 n h hS he hd hx c367 c5503 c1 c3).trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
