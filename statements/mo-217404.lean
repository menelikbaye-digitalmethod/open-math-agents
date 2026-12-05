import Mathlib

/-!
# Cutting a piece of cake that $n$ people value as exactly $w$

Source: https://mathoverflow.net/questions/217404 (posed by Erel Segal-Halevi, after
Stromquist and Woodall, J. Math. Anal. Appl. 108 (1985), 241–248).
Credit: @pmcao

Setting of the source. Given `n` non-atomic value measures on the unit circle `S¹` and
`w ∈ (0, 1)`, let `Ints(n, w)` be the smallest `k` such that for every `n` non-atomic
probability measures on `S¹` there is a union of at most `k` circular intervals (arcs)
whose measure under each of the `n` measures is `w`. Stromquist and Woodall (1985) proved
`⌈n / 2⌉ ≤ Ints(n, w) ≤ n - 1`, and showed `Ints(n, w) = n - 1` whenever `w` is irrational
or a reduced fraction with denominator at least `n`. They left open fractions with
denominator less than `n`, the smallest open case being `n = 4`, `w = 1 / 3`
(`2 ≤ Ints(4, 1 / 3) ≤ 3`).

The concrete yes/no question singled out at the end of the source:
  Is it possible to cut 2 intervals of a circle, such that all 4 measures value it as
  exactly 1/3?
That is, `Ints(4, 1 / 3) ≤ 2` (equivalently `Ints(4, 1 / 3) = 2`, since the lower bound `2`
is known).

Formalization choices. Identifying the unit circle `S¹ = ℝ / ℤ` with `[0, 1]` with `0` and `1`
glued (singletons have measure zero for non-atomic measures), a circular interval from `a` to
`b` (`a, b ∈ [0, 1]`) is `[a, b]` when `a ≤ b` and `[a, 1] ∪ [0, b]` when `b < a` (wrapping
across the seam `0 ~ 1`). Degenerate arcs `a = b` have measure `0` by `NullSingletonClass`, so a union of
two circular arcs represents any union of at most two circular intervals (and any single
non-empty arc can also be split at an interior point into two arcs). Normalized non-atomic
value measures are Borel probability measures `μ i` on `ℝ` with `NullSingletonClass (μ i)`
and `μ i (Set.Icc 0 1) = 1`.
-/

namespace OMA.S_mo_217404

open MeasureTheory

/-- Counterclockwise circular arc from `a` to `b` on `[0, 1]` with endpoints `0` and `1`
identified (`[a, b]` if `a ≤ b`, and the wrap-around arc `[a, 1] ∪ [0, b]` if `b < a`). -/
def circleArc (a b : ℝ) : Set ℝ :=
  if a ≤ b then Set.Icc a b else Set.Icc a 1 ∪ Set.Icc 0 b

theorem main :
    ∀ μ : Fin 4 → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i)) →
      (∀ i, NullSingletonClass (μ i)) →
      (∀ i, μ i (Set.Icc 0 1) = 1) →
      ∃ a₁ b₁ a₂ b₂ : ℝ,
        a₁ ∈ Set.Icc 0 1 ∧ b₁ ∈ Set.Icc 0 1 ∧
        a₂ ∈ Set.Icc 0 1 ∧ b₂ ∈ Set.Icc 0 1 ∧
        ∀ i : Fin 4, μ i (circleArc a₁ b₁ ∪ circleArc a₂ b₂) = (1 : ENNReal) / 3 := by
  sorry

end OMA.S_mo_217404
