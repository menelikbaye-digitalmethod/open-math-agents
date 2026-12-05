import OMAReductions.R_Hadamard_HadamardConjecture_R2

-- Credit: @Oceanswave

/-!
# Hadamard Multiplication Theorem: Normalized-Matrix and Symmetry Reduction

`Hadamard.HadamardConjecture.R2.H1` asks that for odd `a, b : ℕ`, the existence of Hadamard
matrices of orders `4 * a` and `4 * b` implies the existence of a Hadamard matrix of order
`4 * (a * b)`.

This reduction establishes the classical **Hadamard Matrix Normalization Theorem** (`H1`) and
combines it with small-order discharge and `a ↔ b` symmetry:
1. **Normalization (`H1`)**: Every Hadamard matrix `M` of order `n ≥ 1` is sign-equivalent
   (via row and column sign flips) to a normalized Hadamard matrix `N` whose first row and first
   column are identically `+1`.
2. **Base-case discharge and ordering symmetry**: `a = 1` and `b = 1` are discharged directly
   (since `4 * (1 * b) = 4 * b` and `4 * (a * 1) = 4 * a`), leaving odd `a, b` with `3 ≤ a ≤ b`
   by commutativity of `a * b`.

* `H1`: Hadamard Matrix Normalization Theorem for all orders `n ≥ 1`.
* `H2`: Multiplication of normalized Hadamard matrices of orders `4 * a` and `4 * b` for odd
  `3 ≤ a ≤ b`.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H1_R1

/-- Hadamard Matrix Normalization Theorem: every Hadamard matrix of order `n ≥ 1` yields a
normalized Hadamard matrix of the same order whose first row and first column are all `+1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M) →
    ∃ N : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' N ∧
      (∀ i j : Fin n, i.val = 0 → N i j = 1) ∧
      (∀ i j : Fin n, j.val = 0 → N i j = 1)

/-- Normalized Hadamard multiplication for odd `3 ≤ a ≤ b`: given normalized Hadamard matrices
of orders `4 * a` and `4 * b` (first row and column all `+1`), there exists a Hadamard matrix
of order `4 * (a * b)`. -/
def H2 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b → 3 ≤ a → a ≤ b →
    (∃ M : Matrix (Fin (4 * a)) (Fin (4 * a)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * a), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * a), j.val = 0 → M i j = 1)) →
    (∃ M : Matrix (Fin (4 * b)) (Fin (4 * b)) ℝ, Hadamard.IsHadamard' M ∧
      (∀ i j : Fin (4 * b), i.val = 0 → M i j = 1) ∧
      (∀ i j : Fin (4 * b), j.val = 0 → M i j = 1)) →
    ∃ M : Matrix (Fin (4 * (a * b))) (Fin (4 * (a * b))) ℝ, Hadamard.IsHadamard' M

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2.H1 := by
  intro h1 h2 a b ha hb hA hB
  by_cases ha1 : a = 1
  · rw [ha1, one_mul]
    exact hB
  · by_cases hb1 : b = 1
    · rw [hb1, mul_one]
      exact hA
    · have ha3 : 3 ≤ a := by
        obtain ⟨k, rfl⟩ := ha
        omega
      have hb3 : 3 ≤ b := by
        obtain ⟨k, rfl⟩ := hb
        omega
      have hA_norm := h1 (4 * a) (by omega) hA
      have hB_norm := h1 (4 * b) (by omega) hB
      rcases le_total a b with hab | hba
      · exact h2 a b ha hb ha3 hab hA_norm hB_norm
      · rw [mul_comm a b]
        exact h2 b a hb ha hb3 hba hB_norm hA_norm

end OMA.R_Hadamard_HadamardConjecture_R2_H1_R1
