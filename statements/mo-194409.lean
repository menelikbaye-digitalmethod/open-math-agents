import Mathlib

/-!
# Polynomial expressions of roots of unity with integer norm
A polynomial p(z) = a_(k-1) z^(k-1) + ... + a_1 z + 1 with 0/1 coefficients is called
k-magical if no root of p is a root of unity and |p(w)|^2 is a natural number for every
k-th root of unity w. The question states two examples: p(z) = z^3 + z + 1 is 7-magical
and p(z) = z^6 + z^5 + z^2 + 1 is 13-magical.
Formalized here: the integrality part of these two stated examples, namely that
|p(w)|^2 is a natural number for every 7-th root of unity w (for z^3 + z + 1) and for
every 13-th root of unity w (for z^6 + z^5 + z^2 + 1). The clause that no root of p is a
root of unity is not formalized, and neither is the question of for which k such
polynomials exist.

Source: https://mathoverflow.net/questions/194409
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_194409

theorem main :
    (∀ w : ℂ, w ^ 7 = 1 → ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ)) ∧
    (∀ w : ℂ, w ^ 13 = 1 → ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ)) := by sorry

end OMA.S_mo_194409
