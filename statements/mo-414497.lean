import Mathlib

/-!
# Convergence of `∑ φ(n)^k / x^n` by comparison with `∑ n^k / x^n`
The question asks about evaluations of `∑_{n ≥ 1} φ(n)^k / x^n` (`x ≥ 2`, `k ≥ 1`, `φ` Euler's
totient) and states that the series converges by the comparison test, since
`∑ φ(n)^k / x^n ≤ ∑ n^k / x^n`. This file formalizes exactly that stated claim, reading `φ^k(n)`
as the `k`-th power of `φ(n)` as in the bound `φ^k(n) ≤ n^k` used in the question: for real
`x ≥ 2` and `k ≥ 1` both series (indexed from `n = 1`) are summable and the first sum is at most
the second. It does not address a closed form or irrationality.

Source: https://mathoverflow.net/questions/414497

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_414497

theorem main : ∀ (x : ℝ) (k : ℕ), 2 ≤ x → 1 ≤ k →
    Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) ∧
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) ∧
    ∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1) ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by sorry

end OMA.S_mo_414497
