import Mathlib

/-!
# OEIS A266121: earliest injection with 1 + a(n) a(n+1) fibbinary

Source: https://oeis.org/A266121
Credit: Sudharsan Rajendiran

A266121 is the lexicographically first injection of natural numbers beginning with `a(1) = 1` such
that `1 + a(n) a(n+1)` is a fibbinary number (A003714), i.e. has no adjacent 1's in its base-2
representation. The entry (Antti Karttunen, Dec 2015) conjectures that this sequence is also surjective on the positive
integers, i.e. a permutation.

Conventions: offset 1. As in the entry's program, each new term is the least positive integer `k`
not used so far such that `1 + k * a(n)` is fibbinary, where `a(n)` is the previous term. A number
`x` is fibbinary iff `x &&& (2 * x) = 0` (bitwise AND). `terms k` is the list `[a(k+1), ..., a(1)]`
(newest first). If no admissible value existed, `sInf` would return the junk value 0, which would
break the permutation claim.
-/

namespace OMA.S_oeis_a266121

/-- `x` has no two adjacent 1's in binary. -/
def Fibbinary (x : ℕ) : Prop := x &&& (2 * x) = 0

/-- The least unused positive `k` with `1 + k * (newest term)` fibbinary. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Fibbinary (1 + k * l.headD 0)}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A266121(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A266121 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a266121
