import Mathlib

/-!
# OEIS A295339: least k for the inner Theodorus spiral to complete n revolutions

Source: https://oeis.org/A295339
Credit: Sudharsan Rajendiran

With `alpha(j) = arctan(1/sqrt(j))`, the outer discrete Theodorus spiral has arguments
`phi(1) = 0`, `phi(k) = phi(k-1) + alpha(k-1)`, and the inner discrete Theodorus spiral has arguments
`phihat(k) = Sum_{j=0..k-1} (2 alpha(j+1) - alpha(j))` with `phihat(1) = Pi/2`. A295339(n) is
`-1 +` the first position `k ≥ 1` of `n` in `Khat(k) = floor(phihat(k)/(2 Pi))`. A072895(n) is the least
`k` with `Sum_{i=1..k} alpha(i) > 2 n Pi`. The entry conjectures `a(n) = A072895(n) - 2` for
`n ≥ 1`; we state it as `a(n) + 2 = A072895(n)`.

Conventions: the term `j = 0` of the sum is read with `alpha(0) = 0`, so that
`phihat(k) = phi(k) + 2 alpha(k) = Sum_{i=1..k-1} alpha(i) + 2 alpha(k)`; this is the reading that gives
`phihat(1) = Pi/2` (as the entry states) and reproduces the data `15, 52, 108, 184, ...` (it is also
the mirror image of the outer point `z(k)` in the line through `0` and `z(k+1)`). We write this closed
form directly. The entry also writes `phihat(k) = phi(k) + alpha(k)`, which contradicts both
`phihat(1) = Pi/2` and the data, so we do not use it.
-/

namespace OMA.S_oeis_a295339

/-- `alpha j = arctan (1 / sqrt j)` (used for `j ≥ 1`). -/
noncomputable def alpha (j : ℕ) : ℝ := Real.arctan (1 / Real.sqrt j)

/-- The argument of the `k`-th point of the inner discrete Theodorus spiral:
`phihat k = Sum_{i=1..k-1} alpha i + 2 alpha k`. -/
noncomputable def phihat (k : ℕ) : ℝ := (∑ i ∈ Finset.Ico 1 k, alpha i) + 2 * alpha k

/-- `Khat k = floor (phihat k / (2 Pi))`. -/
noncomputable def Khat (k : ℕ) : ℤ := ⌊phihat k / (2 * Real.pi)⌋

/-- A295339(n): `-1 +` the first position `k ≥ 1` of `n` in `Khat`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Khat k = n} - 1

/-- A072895(n): the least `k` with `Sum_{i=1..k} alpha i > 2 n Pi`. -/
noncomputable def theodorus (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 * n * Real.pi < ∑ i ∈ Finset.Icc 1 k, alpha i}

theorem main : ∀ n : ℕ, 1 ≤ n → a n + 2 = theodorus n := by
  sorry

end OMA.S_oeis_a295339
