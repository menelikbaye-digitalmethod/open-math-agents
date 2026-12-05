import Mathlib

/-!
# The Chebyshev lower bound for monic polynomials on [-1, 1]: degrees 1, 2 and 3

The question recalls the well-known theorem (Chebyshev; see Rivlin): if `p(x) = x^n + a_{n-1} x^{n-1}
+ ... + a_0` then `max_{-1 <= x <= 1} |p(x)| >= 2^{1-n}` for `n >= 1`, with equality only for the
normalized Chebyshev polynomial. It then asks for the best bound on `Pr[|p(x)| <= eps]`.

Formalized here: the quoted lower bound `2^{1-n}` on the supremum of `|p|` over `[-1, 1]` for monic
real polynomials of degree `n`, for the special cases `n = 1, 2, 3` (it says that some point of
`[-1, 1]` has `|p(x)| >= 2^{1-n}`). The general `n`, the equality case, and the probability question
are not formalized.

Source: https://mathoverflow.net/questions/124111
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_124111

theorem main : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∀ p : Polynomial ℝ, p.Monic → p.natDegree = n →
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ^ (n - 1) ≤ |p.eval x| := by sorry

end OMA.S_mo_124111
