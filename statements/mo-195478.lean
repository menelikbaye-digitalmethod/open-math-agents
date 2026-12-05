import Mathlib

/-!
# Rank changes with matrix edits

Source: https://mathoverflow.net/questions/195478
Credit: @JeremyDevs

Question (MathOverflow 195478, 2015). Assume we have a rank `r` real matrix
`M ∈ {0,1}^{n×n}`. Assume `W ∈ {0,1}^{n×n}` is a rank `1` real matrix.
Case 1: `M + W ∈ {0,1}^{n×n}`. Could there be tight upper and lower bounds on
`rank(M+W) - rank(M)` depending only on `r`?
Case 2: `M - W ∈ {0,1}^{n×n}`. Could there be tight upper and lower bounds on
`rank(M-W) - rank(M)` depending only on `r`?

`main` states the answer given on the page: in both cases the difference lies between `-1` and
`1` (bounds independent of `r`), and each of the four bounds is attained.

Conventions:
* Matrices are `Matrix (Fin n) (Fin n) ℝ`; "`∈ {0,1}^{n×n}`" is `IsZeroOne`; ranks are
  `Matrix.rank` (natural numbers), so `-1 ≤ rank A - rank M ≤ 1` is written as
  `rank M ≤ rank A + 1 ∧ rank A ≤ rank M + 1`.
* "Tight" is rendered as: for each case and each of the two bounds there are `n`, `M`, `W`
  satisfying the hypotheses for which the bound is attained.
-/

namespace OMA.S_mo_195478

/-- All entries are `0` or `1`. -/
def IsZeroOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- The rank changes by at most one in both cases, and all four bounds are attained. -/
theorem main :
    (∀ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M → IsZeroOne W → W.rank = 1 →
      (IsZeroOne (M + W) → M.rank ≤ (M + W).rank + 1 ∧ (M + W).rank ≤ M.rank + 1) ∧
      (IsZeroOne (M - W) → M.rank ≤ (M - W).rank + 1 ∧ (M - W).rank ≤ M.rank + 1)) ∧
    (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M + W) ∧ (M + W).rank = M.rank + 1) ∧
    (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M + W) ∧ (M + W).rank + 1 = M.rank) ∧
    (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M - W) ∧ (M - W).rank = M.rank + 1) ∧
    (∃ (n : ℕ) (M W : Matrix (Fin n) (Fin n) ℝ), IsZeroOne M ∧ IsZeroOne W ∧ W.rank = 1 ∧
      IsZeroOne (M - W) ∧ (M - W).rank + 1 = M.rank) := by
  sorry

end OMA.S_mo_195478
