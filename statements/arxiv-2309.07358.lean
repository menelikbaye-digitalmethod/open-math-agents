import Mathlib

/-!
# Log-concavity with respect to the number of orbits for infinite tuples of commuting permutations

Source: https://arxiv.org/abs/2309.07358 (Abdesselam, Brunialti, Doan, Velie)
Credit: @marcusbuffett

The paper conjectures that the numbers `A(p, n, k)` of `p`-tuples of commuting permutations of
`[n]` with exactly `k` orbits are log-concave in `k`, and proves the `p = ∞` case. As its
abstract says, that case reduces to the log-concavity in `k` of the generalized Turán number
`E(n, k) = max {a₁ ⋯ a_k : a_i ≥ 1 integers, a₁ + ⋯ + a_k = n}`. This is the paper's
Theorem 1.3, which `main` states: for `n ≥ 3` and `2 ≤ k ≤ n - 1`,
`E(n, k)^2 ≥ E(n, k - 1) E(n, k + 1)`, with strict inequality when moreover
`n ≥ k^2 - 2k + 2`.

`E n k` is the maximum of `∏ a_i` over `a : Fin k → ℕ` with all `a_i ≥ 1` and `∑ a_i = n`
(`Finset.Nat.antidiagonalTuple k n` is the set of `a : Fin k → ℕ` with `∑ a_i = n`).
-/

namespace OMA.S_arxiv_2309_07358

/-- `E(n, k)`: the largest product of `k` positive integers with sum `n`. -/
def E (n k : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)).sup (fun a => ∏ i, a i)

/-- Theorem 1.3 of arXiv:2309.07358. -/
theorem main :
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → E n (k - 1) * E n (k + 1) ≤ E n k ^ 2) ∧
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → k ^ 2 - 2 * k + 2 ≤ n →
      E n (k - 1) * E n (k + 1) < E n k ^ 2) := by
  sorry

end OMA.S_arxiv_2309_07358
