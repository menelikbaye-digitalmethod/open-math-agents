import Mathlib

/-!
# OEIS A353709: Smallest unused number with no binary 1-bit in common with the two previous terms

Source: https://oeis.org/A353709
Credit: Sudharsan Rajendiran

A353709 (offset 0): `a(0) = 0`, `a(1) = 1`; thereafter `a(n)` is the smallest nonnegative integer
not among the earlier terms of the sequence such that `a(n)` and `a(n-1)` have no common 1-bits in
their binary expansions, and likewise `a(n)` and `a(n-2)` (a set-theory analog of A084937). The
OEIS entry conjectures that the sequence is a permutation of the nonnegative integers.

Conventions: disjointness of binary 1-bits is `m &&& x = 0` (bitwise and on `ℕ`). The set of
admissible candidates is always nonempty (a large enough power of two works), and the next term is
taken as its `sInf`. `terms k` lists the first `k + 2` terms `a(0), ..., a(k+1)`, newest first.
A permutation of the nonnegative integers is stated as `Function.Bijective a`.
-/

namespace OMA.S_oeis_a353709

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ m &&& l.getD 0 0 = 0 ∧ m &&& l.getD 1 0 = 0}

/-- The first `k + 2` terms of A353709, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 0]
  | k + 1 => next (terms k) :: terms k

/-- A353709(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).reverse.getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a353709
