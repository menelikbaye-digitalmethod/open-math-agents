import Mathlib

/-!
# Least d such that a degree-2 integer polynomial takes n+1 = 3 integer values in [0, d]

The question asks for the minimum d such that some integer polynomial P of degree n > 1 has
n+1 integer points x with 0 ≤ P(x) ≤ d. This file formalizes only the special case n = 2: the
least natural number d for which some P in Z[x] of degree 2 satisfies 0 ≤ P(x) ≤ d on three
distinct integers x is d = 1 (witness x^2 at x = -1, 0, 1; d = 0 is impossible since a
nonzero polynomial of degree 2 has at most 2 roots).

Source: https://mathoverflow.net/questions/320145
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_320145

theorem main : IsLeast {d : ℕ | ∃ P : Polynomial ℤ, P.natDegree = 2 ∧
    ∃ S : Finset ℤ, S.card = 3 ∧ ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ (d : ℤ)} 1 := by sorry

end OMA.S_mo_320145
