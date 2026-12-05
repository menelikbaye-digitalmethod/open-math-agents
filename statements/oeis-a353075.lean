import Mathlib

/-!
# OEIS A353075: Smallest unused number sharing a factor with a(n-1) a(n-2) + |a(n-1) - a(n-2)|

Source: https://oeis.org/A353075
Credit: Sudharsan Rajendiran

A353075 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number
that has not appeared that shares a factor with `a(n-1) * a(n-2) + |a(n-1) - a(n-2)|`. The OEIS
entry states that the sequence is conjectured to be a permutation of the positive integers.

Conventions: sharing a factor with `m` means `1 < Nat.gcd k m`, and `|a(n-1) - a(n-2)|` is
computed in `ℤ`. The value `m` is always at least 2, so the set of admissible candidates is
nonempty (it contains all large multiples of `m`), and the next term is taken as its `sInf`.
`terms k` lists the first `k + 2` terms, newest first. A permutation of the positive integers is
stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a353075

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    1 < Nat.gcd k (l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0))}

/-- The first `k + 2` terms of A353075, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A353075(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a353075
