import Mathlib

/-!
# A373853: Row sums of A373557.

Source: https://oeis.org/A373853
Credit: @timlantin

The entry (Paolo Xausa, Jun 19 2024; offset 1; data 2, 3, 4, 7, 5, 8, 9, 6, 9, 10, 11, 15, ...)
has the formula line

  Conjecture: a(n) = A373346(n) + A007895(n).

The sequences involved, as their entries define them:

* A371176 (offset 1: 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 28, ...): "Numbers k such that
  A000120(k) <= A001511(k)", in increasing order. A000120(k) is the binary weight of `k` (the sum
  of its binary digits) and A001511(k) is the 2-adic valuation of `2k`, which is `1` plus the
  2-adic valuation of `k`; both sequences have offset 1, so `k` ranges over the positive integers.

* A373345 (offset 1): "Irregular triangle read by rows where row n lists (in decreasing order) the
  elements of the Schreier set encoded by A371176(n)", the encoding being: "interpreting the
  1-based position of the ones in the binary expansion of k (where position 1 corresponds to the
  least significant bit) as the elements of the corresponding Schreier set". For instance row 4 is
  `{3, 2}`, from `A371176(4) = 6 = 110_2`.

* A373346 (offset 1: 1, 2, 3, 5, 4, 6, 7, 5, ...): "Row sums of A373345".

* A373557 (offset 1): "Irregular triangle read by rows where row n lists (in decreasing order) the
  elements of the strong Schreier set encoded by A371176(2*n)", with the same encoding. The
  expression `A371176(2*n)` in that name stands for `2*A371176(n)`: the comment in the entry says
  "Each term k of 2*A371176 can be put into a one-to-one correspondence with a strong Schreier
  set", and the column headed `A371176(2*n)` in its example table reads 2, 4, 8, 12, 16, 20, 24,
  32, 36, 40, 48, 56, which is twice 1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 28 (whereas the terms
  of A371176 with even index are 2, 6, 10, 16, ...). So row `n` of A373557 is the set of positions
  of the ones of `2*A371176(n)`; for instance row 4 is `{4, 3}`, from `12 = 1100_2`. This is also
  what the Mathematica program of the entry computes (the numbers `k` with binary weight less than
  A001511(k), in increasing order, are exactly the numbers `2*A371176(n)`).

* A373853 (offset 1): "Row sums of A373557".

* A007895 (offset 0): "Number of terms in the Zeckendorf representation of n (write n as a sum of
  non-consecutive distinct Fibonacci numbers)". Mathlib's `Nat.zeckendorf n` is the list of the
  indices of the Fibonacci numbers in that representation.

The three sequences of the formula have offset 1 (A007895 has offset 0), so the conjecture is
stated for all `n ≥ 1`. The rows are represented by finite sets, since only the sums of their
elements matter here. `Nat.nth p j` is the `(j+1)`-th natural number satisfying `p`, counting
from the least.
-/

namespace OMA.S_oeis_a373853

/-- A371176, offset 1: the `n`-th positive integer `k` whose binary weight A000120(k) is at most
A001511(k), the 2-adic valuation of `k` plus one. -/
noncomputable def A371176 (n : ℕ) : ℕ :=
  Nat.nth (fun k : ℕ => 0 < k ∧ (Nat.digits 2 k).sum ≤ padicValNat 2 k + 1) (n - 1)

/-- The set encoded by `k`: the 1-based positions of the ones in the binary expansion of `k`,
position 1 being the least significant bit. (The bit of `k` at position `i` can only be a one when
`2 ^ (i - 1) ≤ k`, so `i ≤ k`, and the range `1 ≤ i ≤ k` loses nothing.) -/
def encodedSet (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun i => k.testBit (i - 1) = true)

/-- A373346, offset 1: the sum of row `n` of A373345, that is the sum of the elements of the
Schreier set encoded by `A371176(n)`. -/
noncomputable def A373346 (n : ℕ) : ℕ :=
  ∑ i ∈ encodedSet (A371176 n), i

/-- A373853, offset 1: the sum of row `n` of A373557, that is the sum of the elements of the
strong Schreier set encoded by `2*A371176(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ i ∈ encodedSet (2 * A371176 n), i

/-- A007895, offset 0: the number of terms in the Zeckendorf representation of `n`. -/
def A007895 (n : ℕ) : ℕ :=
  (Nat.zeckendorf n).length

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A373346 n + A007895 n := by
  sorry

end OMA.S_oeis_a373853
