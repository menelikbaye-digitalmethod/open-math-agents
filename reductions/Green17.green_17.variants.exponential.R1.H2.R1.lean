import OMAReductions.R_Green17_green_17_variants_exponential_R1

-- Reduction Green17.green_17.variants.exponential.R1.H2.R1 of step Green17.green_17.variants.exponential.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Rational-Density Reduction of Ben Green's Open Problem 17 (`Green17`)

Eliminates `ℝ`, the real constant `c ∈ (0, 1)`, subtraction `1 - c`, and `∃ᶠ` from
`OMA.R_Green17_green_17_variants_exponential_R1.H2`, reducing the frequent exponential density
bound `(1 - c) ^ n * 3 ^ n ≤ A.card` to the pure natural-number inequality
`(3 * (k - 1)) ^ n ≤ A.card * k ^ n` for an integer `k ≥ 2`.
-/

namespace OMA.R_Green17_green_17_variants_exponential_R1_H2_R1

open Filter

def H1 : Prop :=
  (∃ k : ℕ, 2 ≤ k ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ A : Finset (𝔽₃ n),
    (3 * (k - 1)) ^ n ≤ A.card * k ^ n → Green17.HasRestrictedAP A) →
  (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₃ n),
    (1 - c) ^ n * 3 ^ n ≤ (A.card : ℝ) → Green17.HasRestrictedAP A)

def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ A : Finset (𝔽₃ n),
    (3 * (k - 1)) ^ n ≤ A.card * k ^ n → Green17.HasRestrictedAP A

theorem main : H1 → H2 → OMA.R_Green17_green_17_variants_exponential_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green17_green_17_variants_exponential_R1_H2_R1
