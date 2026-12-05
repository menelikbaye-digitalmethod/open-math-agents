import Mathlib

/-!
# The discrepancy of unsatisfiable matrices and a lower bound for the Komlós conjecture constant

Source: https://arxiv.org/abs/2111.02974 (Dmitriy Kunisky, 2021)
Credit: @marcusbuffett

The discrepancy of `A ∈ ℝ^{m×n}` is `Δ(A) = min_{x ∈ {±1}^n} ‖A x‖_∞`, and
`K(n) = max {Δ(A) : A ∈ ℝ^{n×n}, every column of A has ℓ² norm at most 1}`, `K = sup_n K(n)`.
The Komlós conjecture says `K < ∞`. The paper's main result, Theorem 1.1, is the lower bound
`K(2^k) ≥ 2^(-k/2) + ∑_{a=1}^{k} 2^(-a/2)`, hence `K ≥ ∑_{a ≥ 1} 2^(-a/2) = 1 + √2`.

`main` states Theorem 1.1. Since the maximum defining `K(n)` is attained, `K(n) ≥ t` says that
some `n × n` matrix with columns of ℓ² norm at most 1 has `|(A x)_i| ≥ t` for some row `i`, for
every sign vector `x`. The first conjunct says this for `n = 2^k` and
`t = 2^(-k/2) + ∑_{a=1}^{k} 2^(-a/2)`, writing `2^(-a/2) = (1/√2)^a`. The second conjunct is
`K ≥ 1 + √2`: every `c < 1 + √2` is at most `K(n)` for some `n`.
-/

namespace OMA.S_arxiv_2111_02974

open Matrix

/-- Theorem 1.1 of arXiv:2111.02974: `K(2^k) ≥ 2^(-k/2) + ∑_{a=1}^{k} 2^(-a/2)` and
`K ≥ 1 + √2`. -/
theorem main :
    (∀ k : ℕ, ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) ∧
      ∀ x : Fin (2 ^ k) → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
        ∃ i, (1 / √2) ^ k + ∑ a ∈ Finset.Icc 1 k, (1 / √2) ^ a ≤ |(A *ᵥ x) i|) ∧
    (∀ c : ℝ, c < 1 + √2 → ∃ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ j, ∑ i, A i j ^ 2 ≤ 1) ∧
      ∀ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∃ i, c ≤ |(A *ᵥ x) i|) := by
  sorry

end OMA.S_arxiv_2111_02974
