import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1

-- Reduction Erdos52.erdos_52.R3.H1.R1.H2.R1 of step Erdos52.erdos_52.R3.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Polynomial Sum-Product Reduction of Erdős Problem 52 (`R3.H1.R1.H2.R1`)

Reduces the 3rd-level few-sums/high-additive-energy regime `OMA.R_Erdos52_erdos_52_R3_H1_R1.H2`
completely out of `ε, C : ℝ`, `ℝ`, and all three real powers (`3/2`, `5/2`, `2 - ε`) into the
pure natural-number polynomial inequalities `(A + A).card ^ 2 ≤ A.card ^ 3`,
`A.card ^ 5 ≤ addEnergy A A ^ 2`, and `A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m`.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m) →
  (
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
      (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
      ((A + A).card : ℝ) ≤ (A.card : ℝ) ^ ((3 : ℝ) / 2) →
      (A.card : ℝ) ^ ((5 : ℝ) / 2) ≤ (addEnergy A A : ℝ) →
      C * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ)
  )

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1
