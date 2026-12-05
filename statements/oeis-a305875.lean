import Mathlib

/-!
# OEIS A305875: long inward runs of consecutive Goldbach primes

Source: https://oeis.org/A305875 (OEIS Foundation, CC BY-SA 4.0).

For a Goldbach decomposition `2n = prime(i) + prime(j)`, one may move inward through the
prime sequence, replacing it by `prime(i+1) + prime(j-1)`, then `prime(i+2) + prime(j-2)`,
and so on. Entry A305875 defines `a(n)` as the maximal length of such a run in which every
pair still sums to `2n`. Its comment conjectures that there are only 392 values of `n` with
`a(n) = 1`.

Formalization notes:
* `Nat.nth Nat.Prime r` is the `r`-th prime with zero-based indexing.
* `HasRun n m` includes the initial pair as `k = 0`; thus a run of length three for `n = 12`
  is `5 + 19`, `7 + 17`, `11 + 13`, matching the entry's example.
* `Nat.findGreatest` is bounded by `n`. This is sufficient because a valid run consists of
  distinct positive primes not exceeding `n`; in any case the finiteness statement only uses
  the value equalling one.
-/

namespace OMA.S_oeis_a305875

/-- There is a length-`m` inward run of consecutive prime-index pairs summing to `2n`. -/
def HasRun (n m : ℕ) : Prop :=
  ∃ i j : ℕ, m ≤ j + 1 ∧ ∀ k : ℕ, k < m →
    Nat.nth Nat.Prime (i + k) + Nat.nth Nat.Prime (j - k) = 2 * n

open Classical in
/-- A305875: the maximal length of an inward run of consecutive Goldbach prime pairs. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => HasRun n m) n

/-- The conjectured number of indices for which this maximal run length is one. -/
theorem main : {n : ℕ | a n = 1}.ncard = 392 := by
  sorry

end OMA.S_oeis_a305875
