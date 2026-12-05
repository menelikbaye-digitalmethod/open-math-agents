import Mathlib

/-!
# OEIS A358201: Least unused number sharing a factor with sigma of the largest earlier term

Source: https://oeis.org/A358201
Credit: Sudharsan Rajendiran

A358201 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number
not occurring earlier that shares a factor with `sigma(max_{k=1..n-1} a(k))`, where `sigma` is the
sum of divisors. The entry (Scott R. Shannon and N. J. A. Sloane) conjectures that the sequence is
a permutation of the positive integers.

Conventions: `sigma m = ∑ d ∈ Nat.divisors m, d`; sharing a factor means not coprime. The set of
admissible numbers is nonempty at every step (it contains multiples of `sigma` of the maximum, which
is at least `3`) and the next term is taken as its `sInf`. `terms k` lists the first `k + 2` terms,
newest first; `l.foldr max 0` is the maximum of the earlier terms. A permutation of the positive
integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a358201

/-- The sum of divisors of `m`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ Nat.divisors m, d

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ Nat.Coprime m (sigma (l.foldr max 0))}

/-- The first `k + 2` terms of A358201, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358201(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358201
