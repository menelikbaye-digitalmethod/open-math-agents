import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Conditions for a monotonic integral average

Source: https://mathoverflow.net/questions/266123 (Grove, 1 April 2017)
Credit: @yhay81

For `f : ℝ^n → ℝ`, `a ∈ ℝ^n` and `d > 0`, let `A_d` be the `n`-dimensional cube with edge
length `d` centered at `a` (with edges parallel to the coordinate axes), and let `μ` be the
Lebesgue measure. The question recalls that for `n = 1` the average
`(1 / μ(A_d)) ∫_{A_d} f dμ` is an increasing function of `d` when `f` is convex, and asks
whether convexity of `f` is still enough for every `n`. That claim is stated here, for every
dimension `n`, with "increasing" read as non-decreasing (for a constant `f` the average is
constant). The cube is taken closed; its boundary has measure zero.

Not stated here: the general request for other conditions that make such averages monotone.
-/

namespace OMA.S_mo_266123

open MeasureTheory Set

/-- The closed cube with edge length `d`, centered at `a`, with edges parallel to the axes. -/
def cube {n : ℕ} (a : Fin n → ℝ) (d : ℝ) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Icc (a i - d / 2) (a i + d / 2)

/-- The average of `f` over `cube a d` with respect to Lebesgue measure. -/
noncomputable def average {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (d : ℝ) : ℝ :=
  (volume (cube a d)).toReal⁻¹ * ∫ x in cube a d, f x

theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ConvexOn ℝ univ f →
      ∀ a : Fin n → ℝ, MonotoneOn (fun d => average f a d) (Ioi 0) := by
  sorry

end OMA.S_mo_266123
