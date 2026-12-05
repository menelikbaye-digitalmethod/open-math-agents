import Mathlib

/-!
# arXiv 2412.12311: Conditional Bounds for Prime Gaps with Applications

Source: https://arxiv.org/abs/2412.12311 (Jacques Grah)
Credit: @marcusbuffett

The paper posits Conjecture 1.1, `d_n < √2 · (p_{n+1})^{1/2}` for all `n ≥ 1`, that is
`d_n ^ 2 < 2 p_{n+1}`, where `p_n` is the `n`-th prime and `d_n = p_{n+1} - p_n` is the `n`-th prime
gap. The conjecture is open. This file states two consequences the paper proves from it:

* Corollary 1.4: `d_n < 2 (p_n)^{1/2}` for all `n ≥ 1`.
* Theorem 2.3 (Legendre's conjecture): there is a prime between two successive perfect squares,
  that is, for every `N ≥ 1` some prime `p` satisfies `N ^ 2 < p < (N + 1) ^ 2`.

Reading choices:
* Primes are indexed from 1 as in the paper: `p 1 = 2`, `p 2 = 3`, ..., so `p n` is
  `Nat.nth Nat.Prime (n - 1)`.
* Successive perfect squares are `N ^ 2` and `(N + 1) ^ 2` with `N ≥ 1` (the interval `(0, 1)`
  contains no integer at all).
-/

namespace OMA.S_arxiv_2412_12311

/-- The `n`-th prime, indexed from 1: `p 1 = 2`. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The `n`-th prime gap `d_n = p_{n+1} - p_n`. -/
noncomputable def d (n : ℕ) : ℕ := p (n + 1) - p n

/-- Conjecture 1.1 of the paper: `d_n ^ 2 < 2 p_{n+1}` for every `n ≥ 1`. -/
def Conjecture11 : Prop := ∀ n : ℕ, 1 ≤ n → d n ^ 2 < 2 * p (n + 1)

/-- Corollary 1.4 and Theorem 2.3 of arXiv 2412.12311, both derived from Conjecture 1.1. -/
theorem main :
    Conjecture11 →
      (∀ n : ℕ, 1 ≤ n → (d n : ℝ) < 2 * Real.sqrt (p n)) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ q : ℕ, q.Prime ∧ N ^ 2 < q ∧ q < (N + 1) ^ 2) := by
  sorry

end OMA.S_arxiv_2412_12311
