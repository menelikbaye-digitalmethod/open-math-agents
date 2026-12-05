import OMAReductions.R_Green86_green_86_R1

-- Reduction Green86.green_86.R1.H2.R1 of step Green86.green_86.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Power Reduction of Ben Green's Open Problem 86 (`Green86`)

Eliminates real exponents `c ∈ (0, 1/2]` and `Real.rpow` from `OMA.R_Green86_green_86_R1.H2`,
reducing `(numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ c` to the exact integer-power inequality
`numInInterval A θ t ^ k ≤ A.card` for every integer `k ≥ 2`.
-/

namespace OMA.R_Green86_green_86_R1_H2_R1

open Green86

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, numInInterval A θ t ^ k ≤ A.card) →
  (∀ c : ℝ, 0 < c → c ≤ 1 / 2 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, (numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ c)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, numInInterval A θ t ^ k ≤ A.card

theorem main : H1 → H2 → OMA.R_Green86_green_86_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green86_green_86_R1_H2_R1
