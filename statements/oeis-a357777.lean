import Mathlib

/-!
# OEIS A357777: Smallest unused k sharing a factor with a(n) and coprime to the n-th partial sum

Source: https://oeis.org/A357777
Credit: Sudharsan Rajendiran

A357777 (offset 1): `a(1) = 1`, `a(2) = 2`; thereafter `a(n+1)` is the smallest `k` (not already in
the sequence) such that `gcd(k, a(n)) > 1` and `gcd(k, s(n)) = 1`, where `s(n) = a(1) + ... + a(n)`
is the n-th partial sum. The OEIS entry conjectures that the sequence is a permutation of the
positive integers.

Conventions: the requirement that `k` has not occurred already is not spelled out in the OEIS name,
but it is stated in the entry's example (`a(3) = 4` is the smallest number which has not occurred
already ...) and used in its Mathematica program; we include it, together with `k > 0`. The set of
admissible `k` is always nonempty, and the next term is taken as its `sInf`. `terms k` lists the
first `k + 2` terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a357777

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧ Nat.gcd k l.sum = 1}

/-- The first `k + 2` terms of A357777, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A357777(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357777
