import Mathlib

/-!
# OEIS A357579: Earliest sequence of distinct numbers with no sum of consecutive terms a perfect power

Source: https://oeis.org/A357579
Credit: Sudharsan Rajendiran

A357579 (offset 1) is the lexicographically earliest sequence of distinct numbers (nonnegative
integers) such that no sum of consecutive terms (including a single term) is a square or higher
power of an integer. The entry conjectures that all integers which are not nontrivial powers will
eventually appear in the sequence.

Conventions: `IsPow m` means `m = b ^ e` for some `b` and some `e ≥ 2`; this includes `0` and `1`,
which the entry also treats as powers. The sequence is built greedily: the next term is the least
number not yet used such that it, and each sum of it with a block of immediately preceding terms,
is not a power. A valid next term always exists (only finitely many sums must avoid the sparse set
of powers), so the greedy sequence is infinite and is the lexicographically earliest one.
`terms k` lists the first `k` terms, newest first, so `(l.take k).sum` is the sum of the `k` most
recent terms; the next term is the `sInf` of the admissible values. `a 0 = 0` is a placeholder
outside the offset.
-/

namespace OMA.S_oeis_a357579

/-- `m` is a perfect power `b ^ e` with `e ≥ 2` (including `0` and `1`). -/
def IsPow (m : ℕ) : Prop := ∃ b e : ℕ, 2 ≤ e ∧ m = b ^ e

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ ∀ k, k ≤ l.length → ¬ IsPow (m + (l.take k).sum)}

/-- The first `k` terms of A357579, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (terms k) :: terms k

/-- A357579(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms n).headD 0

theorem main : ∀ m : ℕ, ¬ IsPow m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a357579
