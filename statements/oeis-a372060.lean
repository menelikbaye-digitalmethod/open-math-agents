import Mathlib

/-!
# OEIS A372060: smallest k such that A252867(k) = n

Source: https://oeis.org/A372060
Credit: Sudharsan Rajendiran

A252867 (offset 0): `a(n) = n` if `n ≤ 2`, otherwise the smallest number not occurring earlier
having in its binary representation at least one bit in common with `a(n-2)`, but none with
`a(n-1)` (0, 1, 2, 5, 10, 4, 3, 12, ...). A372060(n) is the smallest `k` such that A252867(k) = n,
or -1 if no such `k` exists. Both A252867 and A372060 are conjectured to be permutations of the
nonnegative integers, in which case they are inverses of each other. Since A252867 is injective by
construction, both claims are equivalent to A252867 being a bijection of `ℕ`, which we state.

Conventions: bitwise AND is `Nat.land`; a bit in common with `x` means `Nat.land m x ≠ 0`. Earlier
terms of A252867 are kept as a list, newest first, and `terms n` holds its first `n + 3` terms.
-/

namespace OMA.S_oeis_a372060

/-- The term of A252867 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ Nat.land m (l.getD 1 0) ≠ 0 ∧ Nat.land m (l.getD 0 0) = 0}

/-- The first `n + 3` terms of A252867, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1, 0]
  | n + 1 => next (terms n) :: terms n

/-- A252867(n). -/
noncomputable def c (n : ℕ) : ℕ := (terms n).reverse.getD n 0

theorem main : Function.Bijective c := by
  sorry

end OMA.S_oeis_a372060
