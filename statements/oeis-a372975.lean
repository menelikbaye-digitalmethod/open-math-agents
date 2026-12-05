import Mathlib

/-!
# OEIS A372975: EKG-like sequence with omega(a(n)) different from omega(a(n-1))

Source: https://oeis.org/A372975
Credit: Sudharsan Rajendiran

A372975 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number such that `a(n)` shares a factor with `a(n-1)` while `omega(a(n)) ≠ omega(a(n-1))`, where
`omega` is the number of distinct prime factors (A001221). The OEIS entry conjectures that the
sequence is a permutation of the positive integers; it also lists the fixed points
`1, 2, 22, 26, 36, 38, 1991, 2023, 2159, 2189, 2627` and says that it is likely that no more exist.
We state both claims as a conjunction.

Conventions: `omega k` is `k.primeFactors.card`; sharing a factor is `1 < Nat.gcd k a(n-1)`. The next
term is the `sInf` of the set of admissible `k` (positive, unused). `terms k` lists the first `k + 2`
terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; the fixed-point claim says that the set of `n ≥ 1` with
`a n = n` is exactly the listed finite set.
-/

namespace OMA.S_oeis_a372975

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧
    k.primeFactors.card ≠ (l.headD 0).primeFactors.card}

/-- The first `k + 2` terms of A372975, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A372975(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      {n : ℕ | 1 ≤ n ∧ a n = n} =
        (({1, 2, 22, 26, 36, 38, 1991, 2023, 2159, 2189, 2627} : Finset ℕ) : Set ℕ) := by
  sorry

end OMA.S_oeis_a372975
