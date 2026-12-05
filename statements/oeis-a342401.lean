import Mathlib

/-!
# A342401: record-setters for the number of distinct sums of distinct
unitary divisors

Source: https://oeis.org/A342401
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that the number of distinct sums
of distinct unitary divisors of `k` (A342400) sets a new record.

Conjecture (verbatim in the comments of A342401): the analogous
sequence of records with all the divisors (A119347) is conjecturally
the highly abundant numbers (A002093), excluding `3` and `10` — i.e.
the set of record-setters for the number of distinct sums of subsets
of `k.divisors` equals `{highly abundant} ∖ {3, 10}`.

## Encoding

* `subSums k` is the number of distinct sums `∑_{d ∈ s} d` over
  subsets `s ⊆ k.divisors`.
* `rec_ k` says `subSums` attains a strict record at `k ≥ 1`.
* `han k` is the A002093 predicate: `σ(k) > σ(m)` for all
  `1 ≤ m < k`.
-/

namespace OMA.S_oeis_a342401

/-- The number of distinct sums of subsets of the divisors of `k`
(sums of distinct divisors of `k`). -/
def subSums (k : ℕ) : ℕ :=
  (k.divisors.powerset.image fun s => s.sum id).card

/-- `k` is a record-setter of `subSums` among positive integers. -/
def rec_ (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < k → subSums m < subSums k

/-- The highly abundant numbers predicate (A002093): `σ(k)` exceeds
`σ(m)` for every `1 ≤ m < k`. -/
def han (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < k → m.divisors.sum id < k.divisors.sum id

/-- The conjecture of A342401: the record-setters of the number of
distinct sums of distinct divisors (A119347) are exactly the highly
abundant numbers (A002093) with `3` and `10` removed. -/
theorem main :
    {k : ℕ | 1 ≤ k ∧ rec_ k}
      = {k : ℕ | han k ∧ k ≠ 3 ∧ k ≠ 10} := by
  sorry

end OMA.S_oeis_a342401
