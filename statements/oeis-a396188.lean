import Mathlib

/-!
# OEIS A396188: index of 2^n in A394166

Source: https://oeis.org/A396188
Credit: Sudharsan Rajendiran

A394166 is the lexicographically earliest sequence of distinct nonnegative integers `a(0), a(1), ...`
whose binary plot has no two pixels at a knight's move distance: the pixel `(n, k)` is set when
bit `k` of `a(n)` is 1, and no two set pixels may differ by `(1, 2)` or `(2, 1)` (in absolute
values of the index and bit coordinates). A396188(n) is the index of `2^n` in A394166, or -1 if
`2^n` does not appear. The entry states the strong conjecture that every power of 2 appears in
A394166; this is what we state.

Conventions: the knight condition only involves pairs of terms with indices differing by 1 or 2, so
the lexicographically earliest sequence is built greedily: each term is the least unused
nonnegative integer compatible with the previous two terms (a large unused power of 2 is always
compatible, so the greedy choice exists). The list `terms n` holds the first `n` terms, newest
first; missing earlier terms are read as 0, which imposes no condition.
-/

namespace OMA.S_oeis_a396188

/-- No set bits of `x` and `y` differ by 2 positions (terms at consecutive indices). -/
def Ok1 (x y : ℕ) : Prop :=
  ∀ k : ℕ, ¬ (x.testBit k ∧ y.testBit (k + 2)) ∧ ¬ (x.testBit (k + 2) ∧ y.testBit k)

/-- No set bits of `x` and `y` differ by 1 position (terms whose indices differ by 2). -/
def Ok2 (x y : ℕ) : Prop :=
  ∀ k : ℕ, ¬ (x.testBit k ∧ y.testBit (k + 1)) ∧ ¬ (x.testBit (k + 1) ∧ y.testBit k)

/-- The greedy next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ Ok1 (l.getD 0 0) m ∧ Ok2 (l.getD 1 0) m}

/-- The first `n` terms of A394166, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => next (terms n) :: terms n

/-- A394166(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).headD 0

/-- Every power of 2 appears in A394166. -/
theorem main : ∀ k : ℕ, ∃ n : ℕ, a n = 2 ^ k := by
  sorry

end OMA.S_oeis_a396188
