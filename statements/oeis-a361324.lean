import Mathlib

/-!
# A361324: the index `k` with `A361321(k) = A000469(n)`, or `-1` if `A000469(n)` never appears

Source: https://oeis.org/A361324
Credit: @trnorga

The entry is the inverse map of the greedy sequence A361321, and its only claim is the conjecture
(Conjectured to be a permutation of the natural numbers (and if so, -1 will never appear)). See
A361104 for the putative inverse permutation.

Reading of the source:
* A000469 is `1 together with products of 2 or more distinct primes`, i.e. the nonprime squarefree
  numbers `1, 6, 10, 14, 15, 21, 22, 26, 30, 33, 34, 35, ...` (offset 1). In Lean it is the
  enumeration by `Nat.nth` of the predicate `Squarefree m ∧ ¬ m.Prime`, whose values from `m = 1`
  up are exactly that list.
* A361321 (offset 1) is the lexicographically earliest infinite sequence of distinct elements of
  A000469 such that for `n > 2` the term `a(n)` has a common factor with `a(n-1)` but not with
  `a(n-2)`. That entry proves (its `Theorem`) that this sequence is produced by the greedy rule
  `a(1) = 1`, `a(2) = 6`, and for `n > 2` the smallest element of A000469 not yet used that
  (i) shares a factor with `a(n-1)`, (ii) is coprime to `a(n-2)`, and (iii) does not divide
  `a(n-1)`. That rule is what `st` and `a` below transcribe; note that `m` not yet used is part of
  the same `sInf`, so the definition is the greedy one at every index.
* A361324(n) is the index `k >= 1` with `A361321(k) = A000469(n)`, and `-1` when A000469(n) never
  occurs, as in `a361324` below (the infimum of an empty set of indices is `0`, which is reported
  as `-1`).
* The conjecture that A361324 is a permutation of the natural numbers is therefore exactly the
  statement that no value is `-1`: the values are positive indices, so only surjectivity is at
  stake, injectivity being inherited from A361321 having distinct terms. The b-file gives the
  first 100000 terms of A361321 (data `1, 6, 10, 35, 21, 33, 22, 14, 91, 39, ...`), and every
  member of A000469 up to 500 occurs among them.
-/

namespace OMA.S_oeis_a361324

/-- A000469 (term `n`, 1-indexed): `1` together with the products of two or more distinct primes,
that is the nonprime squarefree numbers `1, 6, 10, 14, 15, 21, 22, 26, 30, ...`. -/
noncomputable def nthA000469 (n : ℕ) : ℕ := Nat.nth (fun m => Squarefree m ∧ ¬ m.Prime) (n - 1)

/-- State of the greedy construction of A361321 once the terms `a 1, ..., a (k + 2)` are chosen:
the set of terms used so far, the term `a (k + 1)`, and the term `a (k + 2)`. -/
noncomputable def st : ℕ → Finset ℕ × ℕ × ℕ
  | 0 => ({1, 6}, 1, 6)
  | k + 1 =>
    let s := st k
    let m := sInf {m : ℕ | m ∉ s.1 ∧ Squarefree m ∧ ¬ m.Prime ∧ 1 < Nat.gcd m s.2.2 ∧
      Nat.gcd m s.2.1 = 1 ∧ ¬ m ∣ s.2.2}
    (insert m s.1, s.2.2, m)

/-- A361321 (term `n`, 1-indexed): `a 1 = 1`, `a 2 = 6`, and for `n > 2` the smallest squarefree
non-prime not yet used that shares a factor with `a (n - 1)` but not with `a (n - 2)`, and does not
divide `a (n - 1)`. The first terms are `1, 6, 10, 35, 21, 33, 22, 14, 91, 39, 15, 55, ...`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 6 else (st (n - 2)).2.2

/-- A361324 (term `n`, 1-indexed): the index `k` with `A361321(k) = A000469(n)`, or `-1` if
`A000469(n)` never appears in A361321. -/
noncomputable def a361324 (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ a k = nthA000469 n then
    ((sInf {k : ℕ | 1 ≤ k ∧ a k = nthA000469 n} : ℕ) : ℤ) else -1

theorem main : ∀ n : ℕ, 1 ≤ n → a361324 n ≠ -1 := by
  sorry

end OMA.S_oeis_a361324
