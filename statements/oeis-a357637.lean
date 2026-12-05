import Mathlib

/-!
# A357637: Triangle read by rows where T(n,k) is the number of integer partitions of n with half-alternating sum k, where k ranges from -n to n in steps of 2

Source: https://oeis.org/A357637
Credit: @timlantin

The entry (Gus Wiseman, Oct 10 2022) defines the half-alternating sum of a sequence
`(A, B, C, D, E, F, G, ...)` to be `A + B - C - D + E + F - G - ...`, and `T(n,k)` to be the number
of integer partitions of `n` with half-alternating sum `k`, where `k` ranges from `-n` to `n` in
steps of `2`. Its formula field reads: Conjecture: The column sums are A029862.

Conventions.
* A partition is written with its parts in weakly decreasing order, as in the examples of the
  entry (row 9 lists `(3222)`, `(22221)`, ...): `p.parts.sort (· ≥ ·)`.
* Columns. Row `n` of the triangle is `k = -n, -n + 2, ..., n`, so its entry at zero-based
  position `j` is the one with `k = 2 * j - n`. A column of a triangle read by rows is a fixed
  position `j`, NOT a fixed value of `k`; this is the reading that the data of the entry
  requires. The rows `1; 0 1; 0 0 2; 0 0 1 2; 0 0 1 1 3; 0 0 0 2 2 3; 0 0 0 0 5 2 4; ...` have
  columns `1,0,0,...`, `1,0,0,...`, `2,1,1,0,...`, `2,1,2,0,...` with sums `1, 1, 4, 5`, the
  first terms of A029862. A fixed value of `k` is instead a diagonal of the triangle (`k = 0`,
  which the entry calls the central column, reads `1, 0, 1, 0, 2` for `n = 0, 2, 4, 6, 8`) and
  is a different object. In column `j` the sum of the parts with sign `+` is `(n + k) / 2 = j`.
* Column `j` starts at row `n = j` (position `j` exists only in rows `n ≥ j`) and every entry
  below row `2 * j` is zero; the first conjunct states this, so the column sum is the finite
  sum over `j ≤ n ≤ 2 * j` of the second conjunct.
* A029862 is the expansion of `q^(5/24) / (eta(q) * eta(q^2)^2)`, that is (formula field of
  A029862, Michael Somos) `Product_{k>0} 1 / ((1 - x^(2*k))^3 * (1 - x^(2*k-1)))`, with
  offset 0 (`1, 1, 4, 5, 14, 18, 41, 54, 109, ...`). It is stated here as the coefficients of
  that infinite product of formal power series over `ℚ` (product topology on the coefficients),
  in the same way as the merged statement of the twin entry A357638.
-/

namespace OMA.S_oeis_a357637
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The half-alternating sum `A + B - C - D + E + F - G - ...` of a finite sequence: the term at
(zero-based) position `i` has sign `+` when `i % 4` is `0` or `1` and sign `-` otherwise. -/
def halfAlt (l : List ℕ) : ℤ :=
  (l.zipIdx.map fun x : ℕ × ℕ => if x.2 % 4 < 2 then (x.1 : ℤ) else -(x.1 : ℤ)).sum

/-- The entry of row `n` at (zero-based) position `j` of the triangle A357637: the number of
integer partitions of `n`, written with parts in weakly decreasing order, whose half-alternating
sum is `k = 2 * j - n` (the `j`-th value of `k = -n, -n + 2, ..., n`). -/
noncomputable def T (n j : ℕ) : ℕ :=
  (univ.filter fun p : n.Partition => halfAlt (p.parts.sort (· ≥ ·)) = 2 * (j : ℤ) - n).card

/-- The `k = i + 1` factor `1 / ((1 - x^(2k-1)) * (1 - x^(2k))^3)` of the generating function of
A029862. -/
noncomputable def factor (i : ℕ) : ℚ⟦X⟧ :=
  (1 - X ^ (2 * i + 1))⁻¹ * ((1 - X ^ (2 * i + 2))⁻¹) ^ 3

theorem main :
    (∀ j n : ℕ, 2 * j < n → T n j = 0) ∧
    (∀ j : ℕ, ((∑ n ∈ Icc j (2 * j), T n j : ℕ) : ℚ) = coeff j (∏' i : ℕ, factor i)) := by
  sorry

end OMA.S_oeis_a357637
