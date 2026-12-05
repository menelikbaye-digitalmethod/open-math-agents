import Mathlib

/-!
# OEIS A128379: A000012^23 * A000594

Source: https://oeis.org/A128379
Credit: Sudharsan Rajendiran

A128379 is A000012^23 * A000594: the partial-sum operator (A000012, the all-ones lower triangular
matrix) applied 23 times to Ramanujan's tau function A000594. The OEIS entry conjectures: among the
sequences A000012^k * A000594, `k = 23` and `k = 24` are the only `k` generating sequences with zeros
(for instance `a(4) = 0` here). We state, for `k ≥ 1`: the `k`-fold partial sums of `tau` have a
zero at some `n ≥ 1` if and only if `k = 23` or `k = 24`. (The case `k = 0` is Lehmer's question on
the non-vanishing of `tau` and is not part of this statement.)

Conventions: `tau m` is the coefficient of `q^m` in `q * Product_{j ≥ 1} (1 - q^j)^24`, computed in
`ℤ⟦X⟧` with the product truncated to `j ≤ m` (exact for this coefficient). `S 0 n = tau n` and
`S (k+1) n = Sum_{m=1..n} S k m`, for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a128379

open PowerSeries in
/-- Ramanujan's tau function A000594. -/
noncomputable def tau (m : ℕ) : ℤ :=
  PowerSeries.coeff m (X * ∏ j ∈ Finset.Icc 1 m, (1 - X ^ j) ^ 24 : PowerSeries ℤ)

/-- `S k = A000012^k * A000594` (iterated partial sums of `tau`, offset 1). -/
noncomputable def S : ℕ → ℕ → ℤ
  | 0, n => tau n
  | k + 1, n => ∑ m ∈ Finset.Icc 1 n, S k m

/-- A128379(n) = `S 23 n`. -/
noncomputable def a (n : ℕ) : ℤ := S 23 n

theorem main : ∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, 1 ≤ n ∧ S k n = 0) ↔ (k = 23 ∨ k = 24)) := by
  sorry

end OMA.S_oeis_a128379
