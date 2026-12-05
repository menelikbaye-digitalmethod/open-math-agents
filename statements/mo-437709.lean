import Mathlib

/-!
# Intersecting pairs in a union-closed family

Let `F` be a finite union-closed family of nonempty sets with `|F| = n`. The question
states that `F` must contain at least `(2/3) * C(n,2)` unordered pairs of sets with a
common element (every disjoint pair `{A, B}` yields the two distinct intersecting pairs
`{A, A ∪ B}` and `{B, A ∪ B}`), and that the bound is tight for `n = 3`.

This file formalizes exactly those two claims: (1) the bound `(2/3) * C(n,2)`, written
with ordered pairs of distinct sets (each unordered pair is counted twice on both
sides, so the ratio is unchanged): `2 * #offDiag F ≤ 3 * #{(A,B) ∈ offDiag F | A ∩ B ≠ ∅}`;
(2) there is a union-closed family of three nonempty sets with equality. It does not
address the open part (improving the constant for larger `n`).

Source: https://mathoverflow.net/questions/437709

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_437709

theorem main :
    (∀ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → ∅ ∉ F →
      2 * F.offDiag.card ≤
        3 * (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card) ∧
    (∃ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ ∅ ∉ F ∧ F.card = 3 ∧
      2 * F.offDiag.card =
        3 * (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card) := by
  sorry

end OMA.S_mo_437709
