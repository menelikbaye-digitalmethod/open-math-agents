import Mathlib

/-!
# OEIS A356851: Smallest unused number sharing a factor with the previous Omega(a(n)) terms

Source: https://oeis.org/A356851
Credit: Sudharsan Rajendiran

A356851 (offset 1; data 1, 2, 4, 6, 3, 9, 12, 15, 5, 10, ...): `a(1) = 1`, `a(2) = 2`, `a(3) = 4`; for
`n > 3`, `a(n)` is the smallest positive number not occurring earlier such that `a(n)` shares a factor
with the previous `Omega(a(n))` terms, where `Omega` is the number of prime factors counted with
multiplicity (A001222). The OEIS entry states that the sequence is conjectured to be a permutation of
the positive integers.

Conventions: `Omega k = k.primeFactorsList.length`; with the earlier terms `l` listed newest first,
the previous `Omega(k)` terms are `l.take (Omega k)` (if `Omega(k)` exceeds the number of earlier
terms, all earlier terms are used). Sharing a factor is `1 < Nat.gcd k x`. `terms j` lists the first
`j + 3` terms, newest first; the next term is the `sInf` of the admissible numbers (nonempty: a large
power of the product of all earlier terms qualifies). A permutation of the positive integers is
stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a356851

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ ∀ x ∈ l.take k.primeFactorsList.length, 1 < Nat.gcd k x}

/-- The first `j + 3` terms of A356851, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | j + 1 => next (terms j) :: terms j

/-- A356851(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a356851
