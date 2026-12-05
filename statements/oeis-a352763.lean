import Mathlib

/-!
# OEIS A352763: EKG-like sequence with no common 1-bit with the previous term

Source: https://oeis.org/A352763
Credit: Sudharsan Rajendiran

A352763 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number that
has not appeared that shares a factor with `a(n-1)` and whose binary expansion has no 1-bit in
common with the binary expansion of `a(n-1)`. The entry (Scott R. Shannon) conjectures that the
sequence is a permutation of the positive integers.

Conventions: sharing a factor means not coprime; having no 1-bit in common means that the bitwise
and `m &&& a(n-1)` is `0`. The set of admissible numbers is nonempty at every step (it contains
`a(n-1) * 2^j` for large `j`) and the next term is taken as its `sInf`. `terms k` lists the first
`k + 2` terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a352763

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ Nat.Coprime m (l.headD 0) ∧ m &&& l.headD 0 = 0}

/-- The first `k + 2` terms of A352763, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A352763(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a352763
