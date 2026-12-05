import Mathlib

/-!
# The sequences with a_n = sum_{m >= 1} a_{m+n}

Source: https://mathoverflow.net/questions/427663
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks how to find all sequences `(a_n)` of complex numbers with
`a_n = ∑_{m ≥ 0} c_{m,n} a_{m+n}` for all `n`. In the special case `c_{0,n} = 0`, `c_{m,n} = 1`
(`m > 0`) it derives that `a_n = ∑_{m ≥ 1} a_{m+n}` forces `a_n = 2 a_{n+1}` and hence
`a_n = a_0 / 2^n`.

What is formalized: exactly this special case. For `a : ℕ → ℂ` such that for every `n` the
series `∑_{m ≥ 1} a_{m+n}` converges (as a `HasSum` over `ℕ`, indexed by `m ↦ a (m + n + 1)`)
to `a n`, we have `a n = a 0 / 2 ^ n` for all `n`.
What is NOT formalized: the general question (arbitrary coefficients `c_{m,n}`, for example the
binomial case), and the converse (that `a_n = a_0 / 2^n` does satisfy the equation).
-/

namespace OMA.S_mo_427663

theorem main : ∀ a : ℕ → ℂ, (∀ n : ℕ, HasSum (fun m : ℕ => a (m + n + 1)) (a n)) →
    ∀ n : ℕ, a n = a 0 / 2 ^ n := by
  sorry

end OMA.S_mo_427663
