import Mathlib

/-!
# A229816: Partitions whose length is not a part and rank-`n` partitions of `2n`

Source: https://oeis.org/A229816

`1, 0, 2, 2, 4, 5, 9, 11, 18, 23, 34, 44, 63, 80, 111, 142, 190, 242, 319, 402, …` (offset `0`):
`a(n)` is the number of partitions of `n` such that if the length is `k` then `k` is not a part.
Conjecture (George Beck, Jun 23 2019): for all `n ≥ 1`, `a(n - 1)` is the total number of distinct
parts of all partitions of `2 * n` with partition rank `n`.

## Encoding

* `a n` is the number of `P : Nat.Partition n` such that `P.parts.card ∉ P.parts`.
* `maxPart P` is the largest part of `P` (`P.parts.toFinset.sup id`, equal to `0` for the empty
  partition).
* `rank P` is Dyson's partition rank `(maxPart P : ℤ) - (P.parts.card : ℤ)`.
* `distinctParts P` is `P.parts.toFinset.card`.
* `rankDistinctTotal n` is the sum of `distinctParts P` over all `P : Nat.Partition (2 * n)` with
  `rank P = n`.
* `main` states `∀ n : ℕ, 1 ≤ n → a (n - 1) = rankDistinctTotal n`.
-/

namespace OMA.S_oeis_a229816

/-- A229816 (offset `0`): number of partitions of `n` whose length is not a part. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun P => P.parts.card ∉ P.parts)).card

/-- Largest part of a partition (`0` for the empty partition). -/
def maxPart {n : ℕ} (P : Nat.Partition n) : ℕ :=
  P.parts.toFinset.sup id

/-- Dyson's partition rank: largest part minus number of parts. -/
def rank {n : ℕ} (P : Nat.Partition n) : ℤ :=
  (maxPart P : ℤ) - (P.parts.card : ℤ)

/-- Number of distinct parts of a partition. -/
def distinctParts {n : ℕ} (P : Nat.Partition n) : ℕ :=
  P.parts.toFinset.card

/-- Total number of distinct parts over all partitions of `2 * n` with partition rank `n`. -/
noncomputable def rankDistinctTotal (n : ℕ) : ℕ :=
  ∑ P ∈ (Finset.univ : Finset (Nat.Partition (2 * n))).filter (fun P => rank P = (n : ℤ)),
    distinctParts P

theorem main : ∀ n : ℕ, 1 ≤ n → a (n - 1) = rankDistinctTotal n := by
  sorry

end OMA.S_oeis_a229816
