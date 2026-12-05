import Mathlib

/-!
# A173239: row sums of the shifted-partition triangles count the parts `k`

Source: https://oeis.org/A173239

A173239 is the triangle `T(n, j) = A000041(n - 3*j)` for `0 ≤ j ≤ floor(n/3)` (column `j` is the
partition numbers shifted down `3*j` times). Its entry refers to the conjectures in A173238. The
first of them (Gary W. Adamson, 2010): for the triangle with columns shifted down `k` times,
`T_k(n, j) = A000041(n - k*j)`, `0 ≤ j ≤ floor(n/k)`, the row sums are the numbers of parts equal
to `k` in all partitions (A173238 is `k = 2` with row sums A024786; A173239 is `k = 3` with row
sums A024787, "starting with the first 1", i.e. row `n` corresponds to partitions of `n + k`).

`main` states this for every `k ≥ 1`: the sum of row `n` of the `k`-th triangle equals the total
number of parts equal to `k` over all partitions of `n + k`. The partition number `A000041(m)` is
`Fintype.card (Nat.Partition m)`.
-/

namespace OMA.S_oeis_a173239

/-- The partition number `p(m)` (OEIS A000041). -/
def p (m : ℕ) : ℕ := Fintype.card (Nat.Partition m)

/-- The triangle with columns shifted down `k` times: `T_k(n, j) = p(n - k*j)` (used for
`j ≤ n / k`); `k = 3` is A173239. -/
def T (k n j : ℕ) : ℕ := p (n - k * j)

/-- Row sum of row `n` of the `k`-th triangle. -/
def rowSum (k n : ℕ) : ℕ := ∑ j ∈ Finset.range (n / k + 1), T k n j

/-- The total number of parts equal to `k` over all partitions of `m` (A024786 for `k = 2`,
A024787 for `k = 3`). -/
def numParts (k m : ℕ) : ℕ := ∑ π : Nat.Partition m, π.parts.count k

/-- The first of the three A173238 conjectures referenced by A173239 (the other two, on the
matrix-power limit and `P(x) = A_k(x)/A_k(x^k)` with Euler transforms of ruler functions, are not
formalized here): for every `k ≥ 1` and `n ≥ 0`, the row sums of the `k`-shifted partition
triangle are the numbers of parts `k` in all partitions of `n + k`. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → rowSum k n = numParts k (n + k) := by
  sorry

end OMA.S_oeis_a173239
