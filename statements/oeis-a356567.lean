import Mathlib

/-!
# A356567: record runs of primes (2x-1)^2 + 2K

Source: https://oeis.org/A356567
Credit: @jarrettbranch

A356567 lists the numbers that generate increasing numbers of consecutive primes when doubled and
added to the sequence of odd squares (positions of records in A354499): `1, 2, 11, 29, 326`. That
is, `K` is a term when the number of consecutive `x = 1, 2, ...` for which `(2x-1)^2 + 2K` is
prime exceeds that number for every smaller `K`. The entry records: *Conjecture: this list is
complete, since primes get farther apart as numbers increase.*

Conventions:
* `run K` is the number of consecutive `x = 1, 2, ...` with `(2x-1)^2 + 2K` prime, i.e. the least
  `x ≥ 1` for which it is not prime, minus 1. Such an `x` always exists (e.g. `x = K + 1` gives
  the composite `(2K+1)^2 + 2K`, or `x = 2` when `K = 1`).
* A record position is a `K ≥ 1` with `run K' < run K` for every `1 ≤ K' < K`. `main` states that
  the record positions are exactly `1, 2, 11, 29, 326`.
-/

namespace OMA.S_oeis_a356567

/-- The number of consecutive `x = 1, 2, ...` with `(2x-1)^2 + 2K` prime. -/
noncomputable def run (K : ℕ) : ℕ := sInf {x | 1 ≤ x ∧ ¬ ((2 * x - 1) ^ 2 + 2 * K).Prime} - 1

/-- OEIS A356567 conjecture: the list of record positions `1, 2, 11, 29, 326` is complete. -/
theorem main : {K : ℕ | 1 ≤ K ∧ ∀ K' : ℕ, 1 ≤ K' → K' < K → run K' < run K} = {1, 2, 11, 29, 326} := by
  sorry

end OMA.S_oeis_a356567
