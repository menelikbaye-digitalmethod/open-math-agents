import Mathlib

/-!
# Sharpness of Doob's upcrossing inequality

Source: https://mathoverflow.net/questions/479673 (asked in 2024; no answer in the MathOverflow data
dump of 30 September 2026).
Credit: @ricnov

The source. For a martingale `X` (in discrete time `X = (X_n)`), let `U_N(a, b)` denote the number
of upcrossings of `X` through `(a, b)` up to time `N`. Doob's upcrossing inequality states that

  `E[U_N(a, b)] ≤ E[(a - X_N)⁺] / (b - a)`.

Question: is the upper bound sharp? Or equivalently, does there exist a martingale such that this
upper bound is achieved? The author is mostly interested in the case `a < X_0 < b`, and adds that
the bound is known to be achieved by a non constant martingale in continuous time (Brownian motion).

`main` states that the bound is achieved, for every pair `a < b`, by a discrete-time martingale with
`a < X_0 < b`.

Translation choices.
* Discrete time: `X : ℕ → Ω → ℝ` is a martingale (`MeasureTheory.Martingale`) with respect to some
  filtration on some probability space.
* `U_N(a, b)` is Mathlib's `MeasureTheory.upcrossingsBefore a b X N`, the number of upcrossings of
  `[a, b]` completed strictly before time `N`; the inequality of the source holds for it.
* The bound being achieved is read as equality in `(b - a) E[U_N(a, b)] = E[(a - X_N)⁺]` at some
  time `N`, with `E[U_N(a, b)] > 0`. The positivity excludes the trivial cases in which both sides
  vanish (for instance a constant martingale, or one that stays inside `(a, b)`).
* The case of interest in the source, `a < X_0 < b`, is required at every point of `Ω`.
-/

namespace OMA.S_mo_479673

open MeasureTheory

theorem main : ∀ a b : ℝ, a < b →
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (N : ℕ),
      Martingale X ℱ μ ∧ (∀ ω, a < X 0 ω ∧ X 0 ω < b) ∧
      0 < ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ ∧
      (b - a) * ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ = ∫ ω, max (a - X N ω) 0 ∂μ := by
  sorry

end OMA.S_mo_479673
