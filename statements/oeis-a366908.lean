import Mathlib

/-!
# OEIS A366908: lexicographically earliest sequence sharing a factor with n but not with a(n-1)

Source: https://oeis.org/A366908
Credit: Sudharsan Rajendiran

A366908 is the lexicographically earliest infinite sequence of distinct positive integers such that,
for `n > 1`, `a(n)` shares a factor with `n` but does not equal `n`, while not sharing a factor with
`a(n-1)`; here `a(1) = 1`. The entry (Scott R. Shannon, Oct 2023) states the conjecture that the sequence
is a permutation of the positive integers; we state that conjecture.

Conventions: as explained in the entry, to keep the sequence infinite `a(n)` must not have among its
prime factors all the distinct prime factors of `n + 1` (otherwise no `a(n+1)` sharing a factor with
`n + 1` could be coprime to `a(n)`), and conversely any such choice can always be continued (take a
prime of `n + 1` missing from `a(n)` times a large unused prime). Hence the sequence is the greedy one:
`a(n)` is the least unused `m > 0` with `m ≠ n`, `gcd(m, n) > 1`, `gcd(m, a(n-1)) = 1` and
`¬ (n + 1).primeFactors ⊆ m.primeFactors`. The terms are built as a list, newest first; `a 0` is a
placeholder outside the offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a366908

/-- The candidate for `a(n)` given the earlier terms `l` (newest first). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ m ≠ n ∧ 1 < Nat.gcd m n ∧ Nat.gcd m (l.headD 0) = 1 ∧
    ¬ (n + 1).primeFactors ⊆ m.primeFactors}

/-- `terms k` = `[a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- A366908(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a366908
