import Mathlib

/-!
# OEIS A365215: Largest k such that 3^k has exactly n ones in binary

Source: https://oeis.org/A365215
Credit: Sudharsan Rajendiran

A365215(n) (offset 1) is the largest `k` such that the binary representation of `3^k` has exactly
`n` ones, or `-1` if no such `k` exists (Senge and Straus proved that the set of such `k` is finite
for each `n`). The first 22 terms are from Dimitrov and Howe (2021). The entry states that after
`a(22)` the sequence conjecturally continues
`-1, 26, 30, 32, 36, 40, 34, 27, -1, 39, 49, 45, 53, 38, -1, 47, 56, 57, 50, 58, -1, -1, 66, 51, 67,
59, 62, -1`, i.e. these are `a(23), ..., a(50)`. We state this conjectured continuation.

Conventions: `ones k = (Nat.digits 2 (3 ^ k)).count 1` is the number of ones in binary `3^k`. The
list `L` holds the conjectured values of `a(23), ..., a(50)` as integers; for its `i`-th entry `v`
(0-indexed, so `n = 23 + i`), the value `-1` is stated as: no `k` has `ones k = n`; and a value
`v ≥ 0` is stated as: `v` is the greatest element of `{k | ones k = n}`.
-/

namespace OMA.S_oeis_a365215

/-- The number of ones in the binary representation of `3 ^ k`. -/
def ones (k : ℕ) : ℕ := (Nat.digits 2 (3 ^ k)).count 1

/-- The conjectured values `a(23), ..., a(50)`. -/
def L : List ℤ :=
  [-1, 26, 30, 32, 36, 40, 34, 27, -1, 39, 49, 45, 53, 38, -1, 47, 56, 57, 50, 58, -1, -1, 66, 51,
    67, 59, 62, -1]

theorem main : ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) := by
  sorry

end OMA.S_oeis_a365215
