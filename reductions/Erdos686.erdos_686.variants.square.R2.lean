import FormalConjectures.ErdosProblems.«686»

-- Credit: @Oceanswave

namespace OMA.R_Erdos686_erdos_686_variants_square_R2

/-- Lossless pure-`ℕ` binomial-coefficient reduction of Erdős Problem #686 (square variant):
writing a square `N = s^2 ≥ 2` as `(∏_{i=1}^k (m + i)) / (∏_{i=1}^k (n + i))` in `ℚ` with
`k ≥ 2` and `m ≥ n + k` cancels `k!` cleanly into the pure-`ℕ` binomial ratio equation
`b.choose k = s ^ 2 * a.choose k` with `2 ≤ k`, `k ≤ a`, and `a + k ≤ b`, eliminating `ℚ`,
`IsSquare`, and `Finset.Icc` products. -/
def H1 : Prop :=
  (∀ s : ℕ, 2 ≤ s → ∃ k a b : ℕ, 2 ≤ k ∧ k ≤ a ∧ a + k ≤ b ∧
      b.choose k = s ^ 2 * a.choose k) →
  ∀ N ≥ (2 : ℕ), (IsSquare N) → ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
    (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- Pure-`ℕ` binomial-coefficient ratio formulation for all squares `s ^ 2` (`s ≥ 2`). -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ k a b : ℕ, 2 ≤ k ∧ k ≤ a ∧ a + k ≤ b ∧
    b.choose k = s ^ 2 * a.choose k

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.square :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos686_erdos_686_variants_square_R2
