import Mathlib

/-!
# On analytic functions on the complement of a curve without jump across the curve almost everywhere

Source: https://mathoverflow.net/questions/476065 (RandomWalk123, 30 July 2024)
Credit: @sobrien032

Question. Suppose `f` is an analytic function on `ℂ \ ℝ`. Assume that the limits
`f±(x) := lim_{ε → 0+} f(x ± iε)` exist for almost all `x ∈ ℝ`. Assume further that
`f± ∈ L^p(ℝ)` (for some `1 < p < ∞`) and that `f+ = f-` (almost everywhere).

Is it true that `f` extends as an entire function on the complex plane?

`main` states the affirmative answer.

Conventions:
* `ℂ \ ℝ` is `{z : ℂ | z.im ≠ 0}`. A complex number lies on the real axis exactly when its
  imaginary part is zero. `f` is a total function `ℂ → ℂ`; its values on the real axis are not
  part of the data. Analyticity and the extension are required only off that axis, and a power
  series at a non-real point may be taken in a ball small enough to stay in one half-plane, so
  those real-axis values do not affect `AnalyticOnNhd`.
* Analytic means Mathlib's `AnalyticOnNhd`: holomorphic on each connected component of `ℂ \ ℝ`
  separately. The upper and lower half-planes need not determine one another. The asker confirms
  this reading in the comments (two analytic functions, one on each half-plane). In one complex
  variable this is the usual notion of an analytic function on that open set.
* `ε → 0+` is the filter `nhdsWithin (0 : ℝ) (Set.Ioi 0)`. The two traces are the vertical
  approaches `x + iε` and `x - iε`.
* Almost everywhere is Lebesgue measure on `ℝ`, Mathlib's `volume`. A boundary function is any
  representative whose value equals the vertical limit for almost every `x`; its values on a null
  set are arbitrary. `f+ = f-` almost everywhere is `EventuallyEq` along that measure.
* `1 < p < ∞` is one shared exponent `p : ℝ≥0∞` with `(1 : ℝ≥0∞) < p ∧ p < ∞`. Every real
  exponent in `(1, ∞)` occurs as such a `p`, and `p < ∞` excludes the essential-supremum space.
  Membership in `L^p(ℝ)` is Mathlib's `MemLp` (almost-everywhere strongly measurable, with finite
  `L^p` norm). The same `p` is required for both traces, as in the question's "for some `1 < p < ∞`".
* Extending as an entire function means: some `F : ℂ → ℂ` is analytic on all of `ℂ`
  (`AnalyticOnNhd` on `Set.univ`, the standard meaning of entire in this field) and agrees with
  `f` on `ℂ \ ℝ` (`Set.EqOn`). The values of `f` on `ℝ` are not required to equal `F`.

The background paragraph on Riemann–Hilbert problems and Morera's theorem is motivation, not part
of the claim, so it is not stated.
-/

namespace OMA.S_mo_476065

open Filter MeasureTheory Set
open scoped ENNReal

theorem main :
    ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {z : ℂ | z.im ≠ 0} →
      (∃ p : ℝ≥0∞, (1 : ℝ≥0∞) < p ∧ p < ∞ ∧
        ∃ fPlus fMinus : ℝ → ℂ,
          (∀ᵐ x : ℝ, Tendsto (fun ε : ℝ => f ((x : ℂ) + (ε : ℂ) * Complex.I))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fPlus x))) ∧
          (∀ᵐ x : ℝ, Tendsto (fun ε : ℝ => f ((x : ℂ) - (ε : ℂ) * Complex.I))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fMinus x))) ∧
          MemLp fPlus p volume ∧
          MemLp fMinus p volume ∧
          fPlus =ᵐ[volume] fMinus) →
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧ Set.EqOn f F {z : ℂ | z.im ≠ 0} := by
  sorry

end OMA.S_mo_476065
