import Mathlib

/-!
# OEIS A353989: EKG-like sequence with a common 1-bit with the previous term

Source: https://oeis.org/A353989
Credit: Sudharsan Rajendiran

A353989 (offset 1): `a(1) = 1`, `a(2) = 3`; for `n > 2`, `a(n)` is the smallest positive number
that has not appeared, that shares a factor with `a(n-1)` and whose binary expansion has a 1-bit
in common with the binary expansion of `a(n-1)`. Scott R. Shannon conjectured (in the OEIS entry)
that the sequence is a permutation of the positive integers.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first); the next term is
`sInf {m | 0 < m ∧ m ∉ l ∧ 1 < gcd m p ∧ m &&& p ≠ 0}` where `p` is the head of `l` (sharing a
factor means `gcd > 1`; a common 1-bit means the bitwise AND is nonzero). The set is nonempty: for `p ≥ 2`
and `2 ^ j > p`, `m = p * (2 ^ j + 1)` has gcd `p` with `p` and contains all bits of `p`, and
only finitely many of these are used.
`a n` for `n ≥ 1` is the element at position `n - 1` of the reversed list `terms (n - 1)`; the
value at `0` is junk and the conjecture concerns `n ≥ 1` only.
-/

namespace OMA.S_oeis_a353989

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧ m &&& l.headD 0 ≠ 0}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A353989(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a353989
