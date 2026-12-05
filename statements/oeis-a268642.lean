import Mathlib

/-!
# OEIS A268642: Seelmann's sequence

Source: https://oeis.org/A268642
Credit: Sudharsan Rajendiran

Seelmann's sequence A268642 (offset 1): `a(1) = 1`; thereafter `a(n+1) = ceiling(a(n)/2)` unless
this is already in the sequence, in which case `a(n+1) = 3 a(n)`. The entry states the conjecture
that this is a permutation of the positive integers, along with any Seelmann sequence in which
`a(n+1) = M a(n)` when the divide-by-2 rule cannot be applied, for any integer `M > 1` not of the
form `2^N`. We state the conjecture for every such `M` (the case `M = 3` is A268642 itself).

Conventions: `terms M k` lists the first `k + 1` terms of the Seelmann sequence with multiplier
`M`, newest first; `ceiling(x/2)` for a natural number `x` is `(x + 1) / 2`. `seq M n` is the
`n`-th term for `n ≥ 1` (`seq M 0` is a junk value outside the offset). A permutation of the
positive integers is stated as `Set.BijOn (seq M) {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a268642

/-- The first `k + 1` terms of the Seelmann sequence with multiplier `M`, newest first. -/
def terms (M : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let l := terms M k
    (if (l.headD 0 + 1) / 2 ∈ l then M * l.headD 0 else (l.headD 0 + 1) / 2) :: l

/-- The `n`-th term (`n ≥ 1`) of the Seelmann sequence with multiplier `M`. -/
def seq (M n : ℕ) : ℕ := (terms M (n - 1)).headD 0

/-- A268642(n): Seelmann's sequence (multiplier 3). -/
def a (n : ℕ) : ℕ := seq 3 n

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ M : ℕ, 1 < M → (∀ N : ℕ, M ≠ 2 ^ N) →
        Set.BijOn (seq M) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a268642
