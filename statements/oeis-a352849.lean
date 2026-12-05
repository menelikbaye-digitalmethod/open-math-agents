import Mathlib

/-!
# OEIS A352849: least unused k coprime to the two previous terms

Source: https://oeis.org/A352849
Credit: Sudharsan Rajendiran

A352849(n) is the least positive `k` not already in the sequence such that `k` is coprime to
both a(n-1) and a(n-2), starting with a(1) = 1, a(2) = 3, a(3) = 5 (offset 1). The OEIS entry
conjectures that the sequence is a permutation of the positive integers.

Conventions: `terms k` is the list of the first `k + 3` terms, newest first, so
`terms 0 = [5, 3, 1]`; `a n` (for `n >= 1`) is entry `n - 1` of its reversal, and `a 0` is junk
(`0`). (Two consecutive terms are automatically coprime, so being pairwise coprime to a(n-1) and
a(n-2) is the same as being coprime to each of them.) The permutation conjecture is
`Set.BijOn a {n | 1 <= n} {m | 1 <= m}`.
-/

namespace OMA.S_oeis_a352849

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 0 0) ∧ Nat.Coprime k (l.getD 1 0)}

/-- The first `k + 3` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A352849(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a352849
