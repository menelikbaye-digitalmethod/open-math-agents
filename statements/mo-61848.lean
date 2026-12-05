import Mathlib

/-!
# Solutions of sigma(p^n) = sigma(q^m) for odd primes
The question asks which solutions the equation `sigma(p^n) = sigma(q^m)` has over the
integers for odd primes `p, q` and positive exponents `m, n` (besides `p = q, m = n`).
Here `sigma` is the sum-of-divisors function.

This file formalizes only a bounded special case of that question: for all odd primes
`p, q < 60` and all exponents `1 <= n, m <= 6`, the equation
`sigma(p^n) = sigma(q^m)` forces `p = q` and `n = m`. The general question is not claimed.

Source: https://mathoverflow.net/questions/61848

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_61848

open scoped ArithmeticFunction.sigma

theorem main : ∀ p : ℕ, p < 60 → ∀ q : ℕ, q < 60 → p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
    ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ m : ℕ, 1 ≤ m → m ≤ 6 →
      σ 1 (p ^ n) = σ 1 (q ^ m) → p = q ∧ n = m := by sorry

end OMA.S_mo_61848
