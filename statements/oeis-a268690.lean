import Mathlib

/-!
# OEIS A268690: Seelmann-type sequence with multiplier 5

Source: https://oeis.org/A268690
Credit: Sudharsan Rajendiran

A268690 is the variant of Seelmann's sequence A268642 in which `a(1) = 1` and
`a(n+1) = ceiling(a(n)/2)` unless this is already in the sequence, in which case
`a(n+1) = 5 * a(n)` (the data `1, 5, 3, 2, 10, 50, 25, 13, 7, 4, 20, ...` shows that the factor 5
multiplies the previous term `a(n)`). It is conjectured that this is a permutation of the positive
integers, along with any Seelmann sequence in which `a(n+1) = M * a(n)` if the divide by 2 rule is
not permitted, for any integer `M > 1` not of the form `2^N`.

Conventions: `seq M` is the Seelmann-type sequence with multiplier `M` (offset 1), built from
`terms M k`, the list of its first `k + 1` terms, newest first; A268690 is `seq 5`. Permutation of
the positive integers is `Set.BijOn` from the indices `n ≥ 1` onto the positive integers. The
definitions reproduce the 49 terms of the b-file (checked numerically).
-/

namespace OMA.S_oeis_a268690

/-- The next term after the terms `L` (newest first): `ceiling(x/2)` for the newest term `x`,
unless it already occurs, in which case `M * x`. -/
def next (M : ℕ) (L : List ℕ) : ℕ :=
  let x := L.getD 0 0
  if (x + 1) / 2 ∈ L then M * x else (x + 1) / 2

/-- The first `k + 1` terms of the Seelmann-type sequence with multiplier `M`, newest first. -/
def terms (M : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next M (terms M k) :: terms M k

/-- The Seelmann-type sequence with multiplier `M` (offset 1). -/
def seq (M : ℕ) (n : ℕ) : ℕ := (terms M n).reverse.getD (n - 1) 0

/-- A268690(n) (offset 1). -/
def a (n : ℕ) : ℕ := seq 5 n

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ M : ℕ, 1 < M → (∀ N : ℕ, M ≠ 2 ^ N) →
      Set.BijOn (seq M) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a268690
