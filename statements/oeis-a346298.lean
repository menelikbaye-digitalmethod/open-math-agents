import Mathlib

/-!
# OEIS A346298: greedy starting row of an XOR-triangle with distinct rows

Source: https://oeis.org/A346298
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest nonnegative number not in `a(0..n-1)` such that `a(0..n)` forms the
starting row of an XOR-triangle with only distinct values in each row
(`0, 1, 2, 4, 3, 7, 5, 8, 16, 6, 10, …`). Conjecture: the sequence is a permutation of the
nonnegative integers.

Conventions:
* The XOR-triangle of a row `b(0..n)` has row `0` equal to `b`, and row `r+1` given by
  `T(r+1, i) = T(r, i) XOR T(r, i+1)`; row `r` has the entries `T(r, i)` with `i + r ≤ n`.
  `xorRow b r i` is `T(r, i)` (computed from the whole function `b`; only `b 0, …, b n` matter
  for the entries with `i + r ≤ n`).
* `DistinctRows b n`: in the triangle of `b(0..n)` every row has pairwise distinct entries.
* The greedy rule: `a n` is the least `m` not among `a 0, …, a (n-1)` such that the triangle of
  `a(0..n-1), m` has distinct rows; this is phrased with `Function.update a n m`. The sequence
  is specified relationally; it is determined by recursion on `n`, granted that a candidate
  exists at every step, which the source takes for granted.
* "Permutation of the nonnegative integers": `a : ℕ → ℕ` is a bijection.
-/

namespace OMA.S_oeis_a346298

/-- Entry `T(r, i)` of the XOR-triangle with starting row `b`. -/
def xorRow (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => b i
  | r + 1, i => xorRow b r i ^^^ xorRow b r (i + 1)

/-- Every row of the XOR-triangle of `b(0..n)` has pairwise distinct entries. -/
def DistinctRows (b : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r i i' : ℕ, i < i' → i' + r ≤ n → xorRow b r i ≠ xorRow b r i'

/-- `a` satisfies the greedy rule of A346298. -/
def IsA346298 (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast {m : ℕ | (∀ j < n, a j ≠ m) ∧ DistinctRows (Function.update a n m) n} (a n)

/-- A346298 is a permutation of the nonnegative integers. -/
theorem main : ∀ a : ℕ → ℕ, IsA346298 a → Function.Bijective a := by
  sorry

end OMA.S_oeis_a346298
