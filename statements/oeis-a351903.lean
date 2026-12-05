import Mathlib

/-!
# A351903: the smallest `k` whose symmetric representation of `sigma k` has a part of size `n`

Source: https://oeis.org/A351903
Credit: @trnorga

The entry defines `a n` as the smallest `k` such that the symmetric representation of `sigma k`
has at least one part of size `n` (the parts are the rows of OEIS A237270), and records

  Conjecture 2 (Hartmut F. W. Hoft, Jun 10 2024): only the pairs `x = 2 ^ k` and
  `y = 2 ^ (k + 1) - 1`, `k >= 0`, satisfy `a x = y` and `a y = x`.

`main` states that conjecture: if `y` is the least `k` whose representation has a part of size `x`
and, conversely, `x` is the least `k` whose representation has a part of size `y`, then `x` and `y`
are such a pair. Both orders of the pair are allowed, since the conjecture only names the
unordered pair.

Conventions:
* A part of the symmetric representation of `sigma n` is a maximal horizontal segment of its
  upper boundary; the rows of A237270 list them. Each part is the average of the sums of a
  maximal 2-dense sublist of the divisors of `n` and of the sublist that is its mirror image under
  `d ↦ n / d` (OEIS A237270 formula section, A237271 Conjecture 2). `blockSum` and `part` below
  implement exactly that arithmetic: `part n k` is the `k`-th part of the representation of
  `sigma n` for `k < numBlocks n`, and `numBlocks n` is the number of parts.
* `hasPart n m` says that `m` occurs among these parts, and `IsLeast {k | hasPart k m} y` is the
  assertion `a m = y` of the entry (set on the range `1 <= m` of the entry, so `1 <= x`, `1 <= y`).
* The parts so defined coincide with the rows of A237270 for every `n <= 5000`, and the resulting
  values of `a` coincide with the terms of A351903 for every `n <= 1000`.
-/

namespace OMA.S_oeis_a351903

/-- The divisors of `n` that start a maximal 2-dense sublist: those `d` for which every smaller
divisor `e` of `n` satisfies `2 * e < d`. (`1` is always such a divisor, so `n >= 1` has at
least one.) -/
def blockStarts (n : ℕ) : Finset ℕ :=
  (Nat.divisors n).filter (fun d => ∀ e ∈ Nat.divisors n, e < d → 2 * e < d)

/-- The sum of the 2-dense sublist of divisors of `n` that starts at `d`. -/
def blockSum (n d : ℕ) : ℕ :=
  ∑ e ∈ (Nat.divisors n).filter
    (fun e => d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e)), e

/-- The 2-dense sublists of divisors of `n`, ordered by their starting divisor. -/
def blockList (n : ℕ) : List ℕ := (blockStarts n).sort (· ≤ ·)

/-- The number of parts of the symmetric representation of `sigma n`. -/
def numBlocks (n : ℕ) : ℕ := (blockStarts n).card

/-- The sum of the `k`-th 2-dense sublist, counted from the smallest. -/
def blockSumAt (n k : ℕ) : ℕ := blockSum n ((blockList n).getD k 0)

/-- The `k`-th part of the symmetric representation of `sigma n`: the average of the `k`-th and
the `(numBlocks n - 1 - k)`-th 2-dense sublist sums, so that the parts read the same from both
ends, as in row `n` of A237270. -/
def part (n k : ℕ) : ℕ := (blockSumAt n k + blockSumAt n (numBlocks n - 1 - k)) / 2

/-- `hasPart n m`: the symmetric representation of `sigma n` has a part of size `m`. -/
def hasPart (n m : ℕ) : Prop := ∃ k, k < numBlocks n ∧ part n k = m

theorem main :
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      IsLeast {k : ℕ | hasPart k x} y → IsLeast {k : ℕ | hasPart k y} x →
      ∃ k : ℕ, (x = 2 ^ k ∧ y = 2 ^ (k + 1) - 1) ∨ (y = 2 ^ k ∧ x = 2 ^ (k + 1) - 1) := by
  sorry

end OMA.S_oeis_a351903
