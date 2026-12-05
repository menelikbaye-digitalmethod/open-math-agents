import Mathlib

/-!
# OEIS A246779: strictly increasing terms (records) of A246776

Source: https://oeis.org/A246779
Credit: Sudharsan Rajendiran

A246776(n) = floor(prime(n)^(1 + 1/n)) - prime(n+1) for `n ≥ 1`. A246779 lists its strictly
increasing terms: each term is the next value of A246776 that is larger than the previous term,
taken after the first occurrence of the previous term, i.e. the successive record values of
A246776. Farideh Firoozbakht conjectured (Sep 2014) that `a(n) = n + 17` for all `n > 22`.

Conventions: the OEIS data of A246779 begins `0, 1, 4, 6, 9, ...`, i.e. it starts from the value
A246776(2) = 0 (A246776(1) = 1 is not a term); the conjecture `a(23) = 40` matches this indexing.
We therefore take the record values of A246776(k) over `k ≥ 2`: a value `v` is a term iff some
`k ≥ 2` has A246776(k) = v and A246776(j) < v for all `2 ≤ j < k`. These values are listed in
increasing order with `Nat.nth` (0-indexed, offset 1). All terms are nonnegative since the first
one is `0` and they increase. The floor is the real floor of the real power `p ^ (1 + 1/n)`.
-/

namespace OMA.S_oeis_a246779

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A246776(n) = floor(prime(n)^(1 + 1/n)) - prime(n+1), as an integer. -/
noncomputable def b (n : ℕ) : ℤ :=
  ⌊((prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⌋ - (prime (n + 1) : ℤ)

/-- The set of record values of A246776(k) over `k ≥ 2`. -/
def IsRecordValue (v : ℕ) : Prop :=
  ∃ k, 2 ≤ k ∧ b k = (v : ℤ) ∧ ∀ j, 2 ≤ j → j < k → b j < (v : ℤ)

/-- A246779(n) for `n ≥ 1`: the `n`-th record value, in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecordValue (n - 1)

theorem main : ∀ n : ℕ, 22 < n → a n = n + 17 := by
  sorry

end OMA.S_oeis_a246779
