import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Growth of symmetric positive definite integral matrices.

Source: https://mathoverflow.net/questions/63919 (Roland Bacher, 2011).
Credit: @yhay81

The question lets `α_d(N)` be the number of symmetric positive definite integer `d × d` matrices
with entries in `{-N, …, N}`, notes `α_d(N) ∼ c_d N^{d(d+1)/2}`, and asks what is known about the
constants `c_d`. An addition in the question says that `c_d` is the Lebesgue measure of the set
of symmetric `d × d` matrices with entries in `[-1, 1]` that are positive definite. A comment
computes the case `d = 2`: for a symmetric `2 × 2` matrix with entries uniform in `[-1, 1]`, the
probability of being positive definite is `1/9`, so this volume is `8 · 1/9 = 8/9`.

Stated here: that `d = 2` value. A symmetric matrix `[[a, b], [b, c]]` is positive definite iff
`0 < a`, `0 < c` and `b² < a c`. Its free entries are recorded as the point `((a, c), b)` of
`(ℝ × ℝ) × ℝ` (with Lebesgue measure), and the statement is that the set of such points with
`a, b, c ∈ [-1, 1]` and the matrix positive definite has volume `8/9`.

Not stated here: the asymptotic `α_d(N) ∼ c_d N^{d(d+1)/2}` and its identification with this
volume, the constants `c_d` for `d ≥ 3`, and the other values guessed in later comments.
-/

namespace OMA.S_mo_63919

/-- The volume of the positive definite symmetric `2 × 2` matrices with entries in `[-1, 1]`
is `8/9`. -/
theorem main :
    MeasureTheory.volume {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2} = ENNReal.ofReal (8 / 9) := by
  sorry

end OMA.S_mo_63919
