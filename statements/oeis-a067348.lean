import Mathlib

/-!
# A067348: Even numbers n such that binomial(n, [n/2]) is divisible by n.

Source: https://oeis.org/A067348
Credit: @journeyseeker29-dotcom

A067348 lists the even numbers `n` such that `n ∣ binomial(n, ⌊n/2⌋)`:
2, 12, 30, 56, 84, 90, 132, 154, 182, 220, 252, 280, ...

Conjecture (Ralf Stephan, Mar 15 2004, as recorded in the entry): the sequence contains most of
`2 * A000384(k)`, where `A000384(k) = k * (2k - 1)` is the `k`-th hexagonal number.
Exceptions are `k = 8, 18, 20, 23, 35, ...`.

## Formalization notes

* `2 * A000384(k) = 2k(2k - 1)` is always even, so membership in A067348 is just
  `2k(2k - 1) ∣ binomial(2k(2k - 1), k(2k - 1))` (here `⌊n/2⌋ = k(2k - 1)` exactly).
* `Contains most of` is not quantified in the source. We use the standard reading of `most` in
  number theory: the exceptional indices `k` form a set of natural density zero, i.e. the
  proportion of exceptions among `1 ≤ k ≤ N` tends to `0`. The source lists exceptions without
  claiming there are only finitely many, so the stronger `finitely many exceptions` reading is
  not used.
* Indices start at `k = 1` (`A000384(0) = 0` gives `n = 0`, which is not a term).
* Sanity check against the data: `k = 1, 2, 3, 4` give `2, 12, 30, 56` (terms), and `k = 8`
  gives `240`, which is not a term, matching the listed exception.
-/

namespace OMA.S_oeis_a067348

/-- `n` is a term of A067348: `n` is even and `n ∣ binomial(n, ⌊n/2⌋)`. -/
abbrev IsTerm (n : ℕ) : Prop :=
  Even n ∧ n ∣ Nat.choose n (n / 2)

/-- `A000384(k) = k * (2k - 1)`, the `k`-th hexagonal number. -/
def hex (k : ℕ) : ℕ := k * (2 * k - 1)

/-- Stephan's conjecture: the indices `k ≥ 1` for which `2 * A000384(k)` is not a term of A067348
have natural density zero. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun k => ¬ IsTerm (2 * hex k))).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a067348
