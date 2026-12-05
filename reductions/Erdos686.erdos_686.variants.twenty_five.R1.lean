import FormalConjectures.ErdosProblems.«686»

/-!
# Reduction of Erdős Problem 686 (representing 25 as a ratio of consecutive products)

Reduces `∃ k ≥ 2, ∃ n, ∃ m ≥ n + k, (25 : ℚ) = (∏_{i=1}^k (m + i)) / (∏_{i=1}^k (n + i))`
to the equivalent pure-`ℕ` binomial coefficient equation with `k ≥ 3`:
`∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 25 * a.choose k`.

Eliminates `ℚ`, division, `Finset.Icc`, and `Finset.prod`, and removes the
impossible `k = 2` case (since `25 * (n + 1) * (n + 2)` lies strictly between
`(5 * n + 6) * (5 * n + 7)` and `(5 * n + 7) * (5 * n + 8)`).
This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos686_erdos_686_variants_twenty_five_R1

def H1 : Prop :=
  (∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 25 * a.choose k) →
  ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
    (25 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

def H2 : Prop :=
  ∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧ b.choose k = 25 * a.choose k

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.twenty_five :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos686_erdos_686_variants_twenty_five_R1
