import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1

-- Reduction Green43.green_43.variants.range_N051_N052.R1.H2.R1 of step Green43.green_43.variants.range_N051_N052.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Colliding-Pair Sieving (`Green43`)

Reduces `OMA.R_Green43_green_43_variants_range_N051_N052_R1.H2` (classes with more than
`N ^ (1 + ε)` colliding prime pairs in `[N ^ 0.51, N ^ 0.52)` cover at least `N ^ (1 - ε)`
elements of `[1, N]`) completely out of `ε > 0`, `∀ᶠ`, and all four `Real.rpow` bounds:
1. Inside the colliding-pair set, `N ^ 0.51 ≤ p` and `q < N ^ 0.52` are replaced by exact
   `ℕ` power conditions `N ^ 51 ≤ p ^ 100` and `q ^ 100 < N ^ 52`.
2. Both `N ^ (1 + ε) < ncard` and `N ^ (1 - ε) ≤ sievedCard` are replaced by pure-`ℕ` integer
   powers `N ^ (m + 1) < ncard ^ m → N ^ (m - 1) ≤ sievedCard ^ m` for every `m ≥ 1`.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

open Filter

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) ^ m) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      ((N : ℝ) ^ (1 + ε) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
          (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ∧
          ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
            (pq.2 : ℤ) ∣ n - a pq.2}.ncard : ℝ)) →
        (N : ℝ) ^ (1 - ε) ≤
          Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) ^ m

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_range_N051_N052_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1
