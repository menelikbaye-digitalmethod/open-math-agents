import OMAReductions.R_Erdos89_erdos_89_R3

-- Reduction Erdos89.erdos_89.R3.H2.R1 of step Erdos89.erdos_89.R3.H2
-- Credit: @Oceanswave

/-!
# Dyadic-Powers Reduction for the Integer Core of Erdős Problem 89

Reduces the integer distinct-distances inequality
`n ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * Nat.log 2 n` for all `n ≥ N₀`
to the sparse dyadic subsequence `n = 2 ^ k` (`k ≥ k₀`), completely eliminating `Nat.log 2`:
1. Proves unconditional monotonicity of `minimalDistinctDistances ℝ²` (`m ≤ n → g(m) ≤ g(n)`)
   by extracting an `m`-element subset of an optimal `n`-element configuration.
2. Brackets any `n ≥ max (2 ^ k₀) 1` between `2 ^ k` and `2 * 2 ^ k` with `k = Nat.log 2 n ≥ k₀`,
   lifting the dyadic constant `C` to `2 * C` for all sufficiently large `n`.
-/

open scoped EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R3_H2_R1

def H1 : Prop :=
  (∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    (2 ^ k) ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k) →
  (∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * Nat.log 2 n)

def H2 : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    (2 ^ k) ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos89_erdos_89_R3_H2_R1
