import Mathlib

/-!
# OEIS A143527: Best Remaining Lower Approximates of sqrt(2)

Source: https://oeis.org/A143527
Credit: Sudharsan Rajendiran

A143527 is the array D of denominators of the best remaining lower approximates of `x = sqrt 2`,
read by antidiagonals; R(n,k) = N(n,k)/D(n,k) with numerators p = floor(q * sqrt 2) (comment (4) of the entry).
Clark Kimberling conjectures (comments (5) and (6) of the entry):
(5) every (N(n,k+1) - N(n,k))/(D(n,k+1) - D(n,k)) is an upper principal convergent to `x`;
(6) if p/q and s/t are consecutive terms in row n of R, then q*s - p*t = n.
We state both, for all rows `n ≥ 1` and all positions `k`.

Conventions: the array is built row by row as in Clark's comment on the sibling entry A143514
(adapted to lower approximates): the first term of a row is the least positive integer not in an
earlier row; each further term is the least positive integer not in an earlier row whose fractional
part of `k * sqrt 2` is strictly smaller than that of the previous term of the row (so the row is decreasing
in that fractional part, and no term repeats within a row). This construction reproduces the
listed data (checked numerically), and the conjectures were checked for the first 12 terms of the
first 12 rows. Here rows and positions are indexed from 0: `D m k` is D(m+1, k+1).
Principal convergents are `(GenContFract.of (Real.sqrt 2)).convs j`.
-/

namespace OMA.S_oeis_a143527

/-- The row whose terms avoid the set `U` of terms of earlier rows. -/
noncomputable def row (U : Set ℕ) : ℕ → ℕ
  | 0 => sInf {k : ℕ | 0 < k ∧ k ∉ U}
  | n + 1 => sInf {k : ℕ | 0 < k ∧ k ∉ U ∧
      Int.fract ((k : ℝ) * Real.sqrt 2) < Int.fract ((row U n : ℝ) * Real.sqrt 2)}

/-- `used m` is the set of terms in rows `0, ..., m-1`. -/
noncomputable def used : ℕ → Set ℕ
  | 0 => ∅
  | m + 1 => used m ∪ Set.range (row (used m))

/-- D(m+1, k+1): the denominators. -/
noncomputable def D (m k : ℕ) : ℕ := row (used m) k

/-- N(m+1, k+1): the numerators. -/
noncomputable def N (m k : ℕ) : ℤ := ⌊(D m k : ℝ) * Real.sqrt 2⌋

/-- (N(m+1,k+2) - N(m+1,k+1)) / (D(m+1,k+2) - D(m+1,k+1)) as a real number. -/
noncomputable def ratio (m k : ℕ) : ℝ :=
  ((N m (k + 1) - N m k : ℤ) : ℝ) / (((D m (k + 1) : ℤ) - D m k : ℤ) : ℝ)

theorem main :
    (∀ m k : ℕ, ∃ j : ℕ, ratio m k = (GenContFract.of (Real.sqrt 2)).convs j ∧
      Real.sqrt 2 < ratio m k) ∧
    ∀ m k : ℕ, (D m k : ℤ) * N m (k + 1) - N m k * D m (k + 1) = m + 1 := by
  sorry

end OMA.S_oeis_a143527
