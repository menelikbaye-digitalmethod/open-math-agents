import Mathlib

/-!
# OEIS A128380: A097806^24 * A000594

Source: https://oeis.org/A128380
Credit: Sudharsan Rajendiran

A097806 is the pair-sum operator (lower triangular matrix with 1 on the diagonal and the
subdiagonal), so `A097806^k * A000594` is the sequence
`c_k(n) = Sum_{j=0..k} C(k, j) tau(n - j)` (`n ≥ 1`, with `tau(m) = 0` for `m ≤ 0`), where `tau`
is Ramanujan's tau function A000594. A128380 is `c_24` (offset 1; `1, 0, -48, -24, 1104, ...`).
The entry (Gary W. Adamson, 2007) conjectures that in the infinite family of sequences
`A097806^k * A000594`, `k = 1, 2, 3, ...`, the case `k = 24` is the only one with a zero term.

Conventions: `tau m` is the coefficient of `X^m` in `X * Prod_{i=1..m} (1 - X^i)^24` over `ℤ`
(the truncation of the product is exact for this coefficient; `tau 0 = 0`). The family is indexed
by `k ≥ 1` and the terms by `n ≥ 1`.
-/

namespace OMA.S_oeis_a128380

open PowerSeries in
/-- Ramanujan's tau function A000594 (`tau 0 = 0`). -/
noncomputable def tau (m : ℕ) : ℤ :=
  coeff m (X * ∏ i ∈ Finset.Icc 1 m, (1 - X ^ i) ^ 24 : PowerSeries ℤ)

/-- The `n`-th term of `A097806^k * A000594`: `Sum_{j=0..k} C(k, j) tau(n - j)`, with terms of
nonpositive index omitted. -/
noncomputable def c (k n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * (if j < n then tau (n - j) else 0)

/-- A128380(n) = `c 24 n`. -/
noncomputable def a (n : ℕ) : ℤ := c 24 n

theorem main : ∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, 1 ≤ n ∧ c k n = 0) ↔ k = 24) := by
  sorry

end OMA.S_oeis_a128380
