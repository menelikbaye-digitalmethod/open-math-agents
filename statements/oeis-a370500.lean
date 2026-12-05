import Mathlib

/-!
# OEIS A370500: Least unused number coprime to the previous term whose sopfr shares a factor with sopfr of it

Source: https://oeis.org/A370500
Credit: Sudharsan Rajendiran

A370500 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number such that `a(n)` does not share a factor with `a(n-1)` but `sopfr(a(n))` does share a factor
with `sopfr(a(n-1))`, where `sopfr(k)` (A001414) is the sum of the primes dividing `k`, with
repetition. The entry (Scott R. Shannon) conjectures that the sequence is a permutation of the
positive integers, and states that the fixed points begin
`1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998`. We state both as a conjunction; the second
part says that these are exactly the fixed points `n` with `n ≤ 3998`.

Conventions: `sopfr k = (Nat.primeFactorsList k).sum`. Not sharing a factor means `Nat.Coprime`;
sharing a factor means not coprime. The set of admissible numbers is nonempty at every step and the
next term is taken as its `sInf`. `terms k` lists the first `k + 2` terms, newest first. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370500

/-- `sopfr k`, the sum of the prime factors of `k` counted with multiplicity (A001414). -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.headD 0) ∧
    ¬ Nat.Coprime (sopfr m) (sopfr (l.headD 0))}

/-- The first `k + 2` terms of A370500, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370500(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    {n : ℕ | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n} =
      ({1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ) := by
  sorry

end OMA.S_oeis_a370500
