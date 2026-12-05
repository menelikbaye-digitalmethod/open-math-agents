import Mathlib

/-!
# OEIS A316994: binary representation of a(n) appears in that of the partial sum

Source: https://oeis.org/A316994
Credit: Sudharsan Rajendiran

A316994 is the lexicographically earliest sequence of distinct positive terms such that `a(1) = 2`
and for any `n > 0` the binary representation of `a(n)` appears as a substring in the binary
representation of `a(1) + ... + a(n)`. Rémy Sigrist (Jul 2018) conjectures that this sequence is
infinite and that it is a permutation of the natural numbers (positive integers). We state both as
a conjunction.

Conventions: offset 1. The sequence is built greedily: each new term is the least positive integer
`m` not yet used such that the binary representation of `m` is a substring of that of the new
partial sum (this reproduces the listed data). If no admissible `m` exists the sequence stops; then
`sInf` returns the junk value 0, so being infinite is `∀ n ≥ 1, 0 < a n`. Binary substring is
`Nat.digits 2 m <:+: Nat.digits 2 s` (`List.IsInfix`; digits are little-endian, and reversing both
lists preserves the infix relation). `terms k` is the list `[a(k+1), ..., a(1)]` (newest first).
-/

namespace OMA.S_oeis_a316994

/-- The least admissible next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.digits 2 m <:+: Nat.digits 2 (l.sum + m)}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A316994(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: the sequence is infinite and is a permutation of the positive integers. -/
theorem main : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧ Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a316994
