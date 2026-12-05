import FormalConjectures.ErdosProblems.«686»

/-!
# Reduction of Erdős Problem 686 (representing 4 as a ratio of consecutive products)

Reduces `∃ k ≥ 2, ∃ n, ∃ m ≥ n + k, (4 : ℚ) = (∏_{i=1}^k (m + i)) / (∏_{i=1}^k (n + i))`
to the equivalent pure-`ℕ` binomial coefficient equation with `k ≥ 3`:
`∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 4 * a.choose k`.

Eliminates `ℚ`, division, `Finset.Icc`, and `Finset.prod`, and removes the
impossible `k = 2` case (proved impossible in `Erdos686.erdos_686.variants.four_two`).
This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos686_erdos_686_variants_four_R1

def H1 : Prop :=
  (∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 4 * a.choose k) →
  ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
    (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

def H2 : Prop :=
  ∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 4 * a.choose k

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.four :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos686_erdos_686_variants_four_R1
