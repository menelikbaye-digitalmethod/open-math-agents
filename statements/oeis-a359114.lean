import Mathlib

/-!
# OEIS A359114: smallest unused number sharing a factor with a binary Champernowne prefix sum

Source: https://oeis.org/A359114
Credit: Sudharsan Rajendiran

Let the binary Champernowne string (A030302) be the concatenation of the binary expansions of
`1, 2, 3, ...` (most significant bit first): `1 1 0 1 1 1 0 0 1 0 1 ...`, and let `s(n)` be the sum of
its first `n` bits. A359114: a(1) = 1; for `n > 1`, a(n) is the smallest positive number which has
not appeared earlier and shares a factor with `s(n)` (i.e. `gcd (a(n), s(n)) > 1`). The entry
conjectures that the sequence is a permutation of the positive integers; we state this as a
bijection from the indices `n ≥ 1` onto the positive integers.

Conventions: the first `n` bits are taken from the concatenated binary expansions of `1, ..., n`
(which have at least `n` bits). `terms k` is the list `[a(k+1), ..., a(1)]` (newest first), and the
next term after `terms k` uses `s(k+2)`. The definitions reproduce the listed data (checked
numerically).
-/

namespace OMA.S_oeis_a359114

/-- The binary digits of `k`, most significant first. -/
def bin (k : ℕ) : List ℕ := (Nat.digits 2 k).reverse

/-- `s(n)`: the sum of the first `n` bits of the binary Champernowne string `1 10 11 100 ...`. -/
def s (n : ℕ) : ℕ := (((List.range' 1 n).flatMap bin).take n).sum

/-- The next term: the smallest positive number not in `l` sharing a factor with `t`. -/
noncomputable def next (l : List ℕ) (t : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m t}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) (s (k + 2)) :: terms k

/-- A359114(n) for `n ≥ 1` (the value at `0` is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a359114
