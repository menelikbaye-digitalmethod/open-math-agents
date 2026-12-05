import Mathlib

/-!
# What is the maximal convex hull in $\mathbb R^3$ of a tree with fixed total length?

Source: https://mathoverflow.net/questions/223775
Credit: @zaileron

The post defines v(T), for a tree T, as the maximal volume of the convex hull of an embedding
of T in R^3 whose edge lengths are nonnegative and sum to 1. Its open question (which trees
on n nodes maximise v(T)) is not formalized here. What is formalized are the two values the
post states explicitly: for the path P_4 = ABCD with three edges, and for the claw K_{1,3}
with centre O and leaves A, B, C, the maximal volume is exactly 1/162.

Conventions. Points of R^3 are functions Fin 3 → ℝ, and len x is the Euclidean length
sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2). The convex hull of four points P, Q, R, S is a
(possibly degenerate) tetrahedron, whose volume is written in the classical form
|det (Q - P, R - P, S - P)| / 6, the determinant of the 3x3 matrix with these rows.
Points may coincide (degenerate edges of length 0 are allowed, as in the post).

main states four facts: (1) for every path ABCD with total edge length
|AB| + |BC| + |CD| = 1 the tetrahedron ABCD has volume at most 1/162; (2) some such
path attains 1/162; (3) for every claw OA, OB, OC with |OA| + |OB| + |OC| = 1 the
tetrahedron OABC has volume at most 1/162; (4) some such claw attains 1/162.

Proving `main` checks the two values the post states; it does not answer the post's question.

Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.
-/

namespace OMA.S_mo_223775

/-- Euclidean length of a vector of R^3. -/
noncomputable def len (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem main :
    (∀ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 →
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 ≤ 1 / 162) ∧
    (∃ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 ∧
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 = 1 / 162) ∧
    (∀ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 →
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 ≤ 1 / 162) ∧
    (∃ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 ∧
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 = 1 / 162) := by
  sorry

end OMA.S_mo_223775
