import Mathlib

/-!
# OEIS A253581: a(n) = A252867(n) AND A252867(n+2)

Source: https://oeis.org/A253581
Credit: Sudharsan Rajendiran

A252867 (offset 0): `a(n) = n` if `n ≤ 2`, otherwise the smallest number not occurring earlier
having in its binary representation at least one bit in common with `a(n-2)`, but none with
`a(n-1)` (0, 1, 2, 5, 10, 4, 3, 12, ...). A253581(n) (offset 0) is the bitwise AND of A252867(n)
and A252867(n+2) (0, 1, 2, 4, 2, 4, 1, 4, ...). Reinhard Zumkeller conjectured that all natural
numbers occur in A253581. We state: every `m : ℕ` equals A253581(n) for some `n` (the value 0 occurs
at `n = 0`, so this covers both readings of natural numbers).

Conventions: bitwise AND is `Nat.land`; a bit in common with `x` means `Nat.land m x ≠ 0`.
Earlier terms of A252867 are kept as a list, newest first, and `terms n` holds its first `n + 3`
terms; the set in `sInf` is nonempty (large powers of two times a bit of `a(n-2)` avoid the finitely
many used numbers and the bits of `a(n-1)`, as `a(n-1)` and `a(n-2)` have no common bit).
-/

namespace OMA.S_oeis_a253581

/-- The term of A252867 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ Nat.land m (l.getD 1 0) ≠ 0 ∧ Nat.land m (l.getD 0 0) = 0}

/-- The first `n + 3` terms of A252867, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1, 0]
  | n + 1 => next (terms n) :: terms n

/-- A252867(n). -/
noncomputable def c (n : ℕ) : ℕ := (terms n).reverse.getD n 0

/-- A253581(n) = A252867(n) AND A252867(n+2). -/
noncomputable def a (n : ℕ) : ℕ := Nat.land (c n) (c (n + 2))

theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a253581
