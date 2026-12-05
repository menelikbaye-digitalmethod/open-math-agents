import Mathlib

/-!
# Greedy set without Fibonacci differences

For `S` the set of Fibonacci numbers `{1, 2, 3, 5, 8, 13, ...}`, the question considers sets `A` of
natural numbers with no difference in `S`, and the greedy set that starts with `0` and iteratively adds
the smallest possible element. It lists the beginning
`A = {0, 4, 10, 14, 20, 24, 30, 36, 40, 46, 50, 56, 60, 66, 72, 76, 82, ...}`.

This formalizes that the listed 17 elements `L` are exactly the first 17 elements of the greedy set:
`L` starts with `0`; no two distinct entries of `L` differ by a Fibonacci number (a difference `L[j] - L[i]`
with `i < j` that is not positive would give difference `0 = fib 0`, so it is also excluded); and
greediness: every `x` strictly between two consecutive entries of `L` differs by a Fibonacci number from
some earlier entry (so it could not have been added). The density question is NOT formalized.

Source: https://mathoverflow.net/questions/455779

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_455779

/-- `d` is a Fibonacci number (including `fib 0 = 0`; differences are only used for `d > 0` or to
rule out non-increasing lists). -/
def IsFib (d : ℕ) : Prop := ∃ k, Nat.fib k = d

/-- The listed beginning of the greedy set. -/
def L : List ℕ := [0, 4, 10, 14, 20, 24, 30, 36, 40, 46, 50, 56, 60, 66, 72, 76, 82]

theorem main :
    L.head? = some 0 ∧
    (∀ i j, i < j → j < L.length → ¬ IsFib (L[j]! - L[i]!)) ∧
    (∀ j, 1 ≤ j → j < L.length → ∀ x, L[j - 1]! < x → x < L[j]! →
      ∃ i, i < j ∧ IsFib (x - L[i]!)) := by sorry

end OMA.S_mo_455779
