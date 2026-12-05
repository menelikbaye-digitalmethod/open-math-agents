import Mathlib

/-!
# Determinant of 2x2 arrangements of the multiset {1, 1, 1, -1}
The question defines m(S) as the minimum of |det M| over all matrices M whose entries
form the multiset S, and states that a(2) = 2 by taking S = {1, 1, 1, -1}.

This file formalizes only that explicit example: for the multiset S = {1, 1, 1, -1}
(entries in [-1, 1]) every 2 x 2 integer matrix [[a, b], [c, d]] whose entries form S has
|det| = 2 (so m(S) = 2), and such matrices exist. The upper bound a(2) <= 2 over all
multisets S and the higher-dimensional questions are not formalized.

Source: https://mathoverflow.net/questions/82721

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_82721

theorem main :
    (∃ a b c d : ℤ, ({a, b, c, d} : Multiset ℤ) = {1, 1, 1, -1}) ∧
    (∀ a b c d : ℤ, ({a, b, c, d} : Multiset ℤ) = {1, 1, 1, -1} →
      |Matrix.det !![a, b; c, d]| = 2) := by sorry

end OMA.S_mo_82721
