import Mathlib

/-!
# OEIS A366111: Smallest unused k with |k - a(n-1)| > 1 dividing k * a(n-1)

Source: https://oeis.org/A366111
Credit: Sudharsan Rajendiran

A366111 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number that
has not yet appeared such that `|a(n) - a(n-1)|` is a divisor of `a(n) * a(n-1)`, and where
`|a(n) - a(n-1)| > 1`. The OEIS entry states that the sequence is conjectured to be a permutation of
the positive integers.

Conventions: `terms k` lists the first `k + 2` terms, newest first, and the next term is the `sInf`
of the set of admissible `k` (were that set ever empty, `sInf` would give `0`, which would make the
conjecture false; the conjecture thus also asserts that the sequence is always defined). The
absolute difference is `Int.natAbs ((k : ℤ) - h)`. A permutation of the positive integers is stated
as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a366111

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Int.natAbs ((k : ℤ) - (l.headD 0 : ℤ)) ∧
    Int.natAbs ((k : ℤ) - (l.headD 0 : ℤ)) ∣ k * l.headD 0}

/-- The first `k + 2` terms of A366111, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A366111(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a366111
