import Mathlib

/-!
# A339106: Triangle `T(n, k) = sigma(n - k + 1) * p(k - 1)`

Source: https://oeis.org/A339106

`1, 3, 1, 4, 3, 2, 7, 4, 6, 3, 6, 7, 8, 9, 5, 12, 6, 14, 12, 15, 7, …` (offset `1`):
triangle read by rows `T(n, k) = A000203(n - k + 1) * A000041(k - 1)` for `n ≥ 1`, `1 ≤ k ≤ n`.

Conjectures (OEIS A339106):
* Conjecture 1: `T(n, k)` is the sum of all divisors of all `(n - k + 1)`'s in the `n`-th row of
  triangle A176206 (offset `1`), and the same for triangle A340061.
* Conjecture 2: the sum of row `n` equals `A066186(n)`, the sum of all parts of all partitions
  of `n`.

## Encoding

* `p n` is the partition number `A000041(n) = Fintype.card (Nat.Partition n)`.
* `sigma n` is the sum of divisors `A000203(n) = ∑ d ∈ n.divisors, d`.
* `T n k = sigma (n - k + 1) * p (k - 1)` for `n ≥ 1`, `1 ≤ k ≤ n`.
* `a000070 n = ∑ j ∈ Finset.range (n + 1), p j` is the partial sum of partition numbers.
* `a176206Row n` is the `n`-th row of A176206 (length `a000070 (n - 1)`, where each column `c`
  increases by `1` per row starting from the first row `r` with `c ≤ a000070 (r - 1)`).
* `a340061Row n` is the `n`-th row of A340061 (`n` blocks, the `m`-th block consisting of
  `p (n - m)` copies of `m` for `1 ≤ m ≤ n`).
* `sumDivisorsOfValue row v` is the sum of `sigma x` over all occurrences of `v` in `row`.
* `a066186 n` is `∑ P : Nat.Partition n, P.parts.sum`.
* `main` states both Conjecture 1 (for A176206 and A340061) and Conjecture 2.
-/

namespace OMA.S_oeis_a339106

/-- Partition number `A000041(n)`. -/
noncomputable def p (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Sum of positive divisors `A000203(n)`. -/
def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- A339106 (offset `1`): `T(n, k) = sigma(n - k + 1) * p(k - 1)`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sigma (n - k + 1) * p (k - 1)

/-- Partial sums of partition numbers `A000070(n) = ∑_{j=0..n} p(j)`. -/
noncomputable def a000070 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), p j

/-- The `n`-th row of irregular triangle A176206 (offset `1`): row `n` has length
`A000070(n - 1)` and each column `c` gives the positive integers starting from the first row
`r` with `c ≤ A000070(r - 1)`. -/
noncomputable def a176206Row (n : ℕ) : List ℕ :=
  (List.range' 1 (a000070 (n - 1))).map fun c =>
    ((Finset.Icc 1 n).filter (fun r => c ≤ a000070 (r - 1))).card

/-- The `n`-th row of irregular triangle A340061 (offset `1`): `n` blocks, where the `m`-th
block consists of `A000041(n - m)` copies of `m` (`1 ≤ m ≤ n`). -/
noncomputable def a340061Row (n : ℕ) : List ℕ :=
  (List.range' 1 n).flatMap fun m => List.replicate (p (n - m)) m

/-- Sum of all divisors of all occurrences of `v` in `row`. -/
def sumDivisorsOfValue (row : List ℕ) (v : ℕ) : ℕ :=
  ((row.filter (· == v)).map sigma).sum

/-- A066186 (offset `0`): sum of all parts of all partitions of `n`. -/
noncomputable def a066186 (n : ℕ) : ℕ :=
  ∑ P : Nat.Partition n, P.parts.sum

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      T n k = sumDivisorsOfValue (a176206Row n) (n - k + 1) ∧
      T n k = sumDivisorsOfValue (a340061Row n) (n - k + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, T n k) = a066186 n) := by
  sorry

end OMA.S_oeis_a339106
