import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

/-!
# Reduction Green43.green_43.variants.range_N051_N052.R1.H2.R1.H2.R1: m = 1 vs m ≥ 2

The parent asks for an integer-power comparison of the sieved cardinality
at every scale `m ≥ 1`. That family splits into the seed scale `m = 1`
(H1) and the higher scales `m ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R1

open Green43

/-- The integer-power sieved-cardinality bound at the seed scale `m = 1`. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (1 + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ 1) →
      N ^ (1 - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) ^ 1

/-- The integer-power sieved-cardinality bound at every scale `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) ^ m

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1.H2 := by
  intro h1 hrest m hm
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact h1
  · have : 2 ≤ m := by omega
    exact hrest m this

end OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R1
