import OMAReductions.R_Erdos1083_erdos_1083_R2

-- Reduction Erdos1083.erdos_1083.R2.H2.R1 of step Erdos1083.erdos_1083.R2.H2
-- Credit: @Oceanswave

/-!
# Integer-Power & `Real.rpow`-Free Sparse-Case Reduction of Erdős Problem 1083 (`R2.H2.R1`)

Reduces `OMA.R_Erdos1083_erdos_1083_R2.H2` completely out of `Real.rpow`, `c : ℝ`, and division
`/`: raising both sides of both fractional-power inequalities to the `(d + 1)`-th power reduces
the hyperplane-sparsity condition and the distinct-distances lower bound losslessly to the
pure-`ℕ` power inequalities `P.card ^ d ≤ Q.card ^ (d + 1)` and
`P.card ^ 2 ≤ (K * distinctDistances P) ^ (d + 1)` with `1 ≤ K`.
-/

namespace OMA.R_Erdos1083_erdos_1083_R2_H2_R1

open scoped EuclideanGeometry

def H1 : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∃ K : ℕ, 1 ≤ K ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →
    (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
      (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧ P.card ^ d ≤ Q.card ^ (d + 1)) →
    P.card ^ 2 ≤ (K * distinctDistances P) ^ (d + 1)) →
  (
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →
      (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
        (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧
        (P.card : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (Q.card : ℝ)) →
      c * (P.card : ℝ) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (distinctDistances P : ℝ)
  )

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ K : ℕ, 1 ≤ K ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →
    (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
      (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧ P.card ^ d ≤ Q.card ^ (d + 1)) →
    P.card ^ 2 ≤ (K * distinctDistances P) ^ (d + 1)

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1083_erdos_1083_R2_H2_R1
