import OMAReductions.R_Erdos773_erdos_773_R1

-- Reduction Erdos773.erdos_773.R1.H2.R1 of step Erdos773.erdos_773.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 773 (`R1.H2.R1`)

Reduces `OMA.R_Erdos773_erdos_773_R1.H2` (dyadic-scale Sidon subsets of squares) completely out
of `ℝ`, `Real.rpow`, `ε > 0`, and `Filter.atTop` into the pure-`ℕ` power bound
`(2 ^ k) ^ (m - 1) ≤ A.card ^ m` for every integer `m ≥ 2` and all sufficiently large `k`,
lifting back via `m = max 2 ⌈1 / ε⌉₊` and `m`-th roots.
-/

namespace OMA.R_Erdos773_erdos_773_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      (2 ^ k) ^ (m - 1) ≤ A.card ^ m ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
        ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
          a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  )

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      (2 ^ k) ^ (m - 1) ≤ A.card ^ m ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → OMA.R_Erdos773_erdos_773_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos773_erdos_773_R1_H2_R1
