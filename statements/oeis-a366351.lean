import Mathlib

/-!
# OEIS A366351: Smallest unused number whose binary string contains a binary prime factor of a(n-1)

Source: https://oeis.org/A366351
Credit: Sudharsan Rajendiran

A366351 (offset 1, Scott R. Shannon, Oct 2023): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is
the smallest positive number that has not yet appeared whose binary string value contains at least
one binary prime factor of `a(n-1)` (example: `a(6) = 6 = 110_2` contains `10_2 = 2`, a prime
factor of `a(5) = 10`). The entry states that it is conjectured all numbers appear.

Conventions: the binary string of `k` contains that of `p` iff the list `Nat.digits 2 p` (least
significant digit first) is a contiguous sublist (`List.IsInfix`, `<:+:`) of `Nat.digits 2 k`;
reversing both lists does not change this relation. For `n > 2` the previous term is at least 2,
so it has a prime factor `p`, and the set of admissible candidates is infinite (it contains
`p * 2^j` for all `j`); the next term is taken as its `sInf`. `terms k` lists the first `k + 2`
terms, newest first. All positive numbers appear: every `m ≥ 1` equals `a n` for some `n ≥ 1`.
-/

namespace OMA.S_oeis_a366351

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    ∃ p ∈ (l.getD 0 0).primeFactors, Nat.digits 2 p <:+: Nat.digits 2 k}

/-- The first `k + 2` terms of A366351, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A366351(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a366351
