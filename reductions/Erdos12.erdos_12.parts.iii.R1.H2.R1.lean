import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1

-- Reduction Erdos12.erdos_12.parts.iii.R1.H2.R1 of step Erdos12.erdos_12.parts.iii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Dyadic-Sum Boundedness Reduction of Erdős Problem 12 part (iii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos12_erdos_12_parts_iii_R1.H2` completely out of `ℝ`, `Summable`, `Set.Infinite`,
and `Erdos12.IsGood`: for every `A : Set ℕ` with `∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c`,
there exists `M : ℕ` bounding every cleared-denominator finite dyadic partial sum
`∑ k ∈ Finset.range K, ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) ≤ M * 2 ^ K`.
-/

namespace OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  (∀ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c) →
    ∃ M : ℕ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) ≤ M * 2 ^ K) →
  (
    ∀ A : Set ℕ, Erdos12.IsGood A →
      Summable (fun k : ℕ =>
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ))
  )

def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c) →
    ∃ M : ℕ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) ≤ M * 2 ^ K

theorem main : H1 → H2 → OMA.R_Erdos12_erdos_12_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
