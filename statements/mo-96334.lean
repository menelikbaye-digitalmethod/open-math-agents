import Mathlib

/-!
# Counting Egyptian fractions with bounded denominators (OEIS A020473)

The question asks how to compute the terms of OEIS A020473, the number of ways
of writing `1` as a sum of reciprocals of positive integers that are at most `n`
(repetitions allowed, order irrelevant). A representation is the multiplicity
vector `b` with `b k` copies of `1/(k+1)` for `k < n`, and `∑ b k / (k+1) = 1`.
Since each term is at most `1`, `b k ≤ k + 1` is automatic, so the search space is
the box `b k ∈ {0, ..., k+1}`.

Only the explicit finite special case n = 1, ..., 6 is formalized: the values
`1, 2, 3, 5, 6, 13` listed in the OEIS entry.

Source: https://mathoverflow.net/questions/96334

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_96334

/-- Number of partitions of `1` into reciprocals of positive integers `≤ n`. -/
def egyptCount (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
    (fun b : Fin n → ℕ => ∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)).card

theorem main : (List.range 6).map (fun i => egyptCount (i + 1)) = [1, 2, 3, 5, 6, 13] := by sorry

end OMA.S_mo_96334
