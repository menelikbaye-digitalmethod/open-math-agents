import Mathlib

/-!
# Partial resolution of the Erdős–Straus, Sierpiński and generalized Erdős–Straus conjectures

Source: arXiv:2502.20935 (Philemon Urbain Mballa), Conjecture 1 (end of Section 11).
Credit: @marcusbuffett

The second formula of the paper produces `4 / n = 1 / x₀ + 1 / y + 1 / z` from a perfect square
`t₀^2 (4 x₀ - n)^2 - 2 n x₀ t₀ = q^2`, and the paper conjectures that such a perfect square
always exists:

Conjecture 1. For all `n ∈ ℕ` with `n ≥ 2`, there exist `(x₀, t₀) ∈ (ℕ*)^2` such that
`t₀^2 (4 x₀ - n)^2 - 2 n x₀ t₀ = q^2`, `q ∈ ℕ`.

Conventions, as in the source: `ℕ*` is the set of positive integers and `ℕ` contains `0`. The
left-hand side is evaluated in `ℤ` (the factor `4 x₀ - n` may be negative), and the source puts no
further condition on `x₀`, `t₀` or `q`.
-/

namespace OMA.S_arxiv_2502_20935

/-- Conjecture 1 of arXiv:2502.20935: for every `n ≥ 2` there are positive integers `x₀, t₀` and a
natural number `q` with `t₀^2 (4 x₀ - n)^2 - 2 n x₀ t₀ = q^2`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ x₀ t₀ : ℕ, 0 < x₀ ∧ 0 < t₀ ∧
        ∃ q : ℕ, (t₀ : ℤ) ^ 2 * (4 * (x₀ : ℤ) - n) ^ 2 - 2 * n * x₀ * t₀ = (q : ℤ) ^ 2 := by
  sorry

end OMA.S_arxiv_2502_20935
