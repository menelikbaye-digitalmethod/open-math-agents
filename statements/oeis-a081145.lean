import Mathlib

/-!
# OEIS A081145: the absolute differences of the Slater-Vélez permutation are a permutation

Source: https://oeis.org/A081145
`a(1) = 1`; thereafter, `a(n)` is the least positive integer which has not already occurred and is
such that `|a(n) - a(n-1)|` is different from any `|a(k) - a(k-1)|` which has already occurred.
Offset 1, terms 1, 2, 4, 7, 3, 8, 14, 5, 12, 20, 6, ... P. J. Slater and W. Y. Vélez (Pacific J.
Math. 71 (1977)) prove that `a` is a permutation of the positive integers.
Conjecture (Slater and Vélez, 1977, as reported in the entry by Ferenc Adorjan, Apr 03 2007): the
absolute difference sequence A308007, `|a(n+1) - a(n)|` for `n ≥ 1` (terms 1, 2, 3, 4, 5, 6, 9, 7,
8, 14, ...), is also a permutation of the positive integers. The entry now reports a proof
(Andreas Floros, A note on the Slater-Vélez permutation, arXiv:2610.15860, 2026).

Conventions. At step `n`, the terms that have already occurred are `a(1), ..., a(n-1)` and the
differences that have already occurred are `|a(k) - a(k-1)|` for `2 ≤ k ≤ n-1`. `main` quantifies
over every `s : ℕ → ℕ` with `s 1 = 1` that obeys the rule at every `n ≥ 2` (`s 0` is unused). The
rule can always be met (a value far enough above all earlier terms and differences qualifies) and
determines `s n` from the earlier terms, so exactly one such sequence exists on `n ≥ 1`.
Differences are taken in `ℤ`. "Is a permutation of the positive integers" is `Set.BijOn` from
`{n | 1 ≤ n}` onto the positive integers, with A308007's offset 1: its term `n` is
`|a(n+1) - a(n)|`. The rule already makes these differences positive and pairwise distinct, so the
content of the conjecture is that every positive integer occurs among them. The rule reproduces
the 70 listed terms of A081145, and its differences the 73 listed terms of A308007 (and, with
signs, of A099004).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a081145

/-- The defining rule of A081145 at an index `n ≥ 2`: `s n` is the least positive integer that is
not among `s 1, ..., s (n-1)` and whose distance from `s (n-1)` differs from every earlier distance
`|s k - s (k-1)|`, `2 ≤ k ≤ n-1`. -/
def Rule (s : ℕ → ℕ) (n : ℕ) : Prop :=
  IsLeast {v : ℕ | 0 < v ∧ (∀ i, 1 ≤ i → i < n → s i ≠ v) ∧
      ∀ k, 2 ≤ k → k < n → |(v : ℤ) - s (n - 1)| ≠ |(s k : ℤ) - s (k - 1)|} (s n)

theorem main :
    ∀ s : ℕ → ℕ, s 1 = 1 → (∀ n, 2 ≤ n → Rule s n) →
      Set.BijOn (fun n => |(s (n + 1) : ℤ) - s n|) {n : ℕ | 1 ≤ n} {m : ℤ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a081145
