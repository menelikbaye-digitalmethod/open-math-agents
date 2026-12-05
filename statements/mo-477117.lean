import Mathlib

/-!
# Null uncountable sets as images of increasing functions with dense countable discontinuities

Source: https://mathoverflow.net/questions/477117

Result A states that if `f : D → ℝ` is an increasing function on a bounded nondegenerate interval
`D ⊆ ℝ` with discontinuities on a dense countable subset of `D` whose jump values sum to
`volume D`, then `f '' D` is a null uncountable set.

Question (Converse B): Is every Lebesgue-null uncountable subset `S ⊆ ℝ` the image `f '' D` of
some increasing function `f : D → ℝ` on a bounded nondegenerate interval `D` whose discontinuity
set in `D` is countable and dense in `D` and whose jump values sum to `volume D`?
-/

namespace OMA.S_mo_477117

open MeasureTheory

/-- Points of `D` where `f` is not continuous within `D`. -/
def discontSet (f : ℝ → ℝ) (D : Set ℝ) : Set ℝ :=
  {x ∈ D | ¬ ContinuousWithinAt f D x}

/-- The jump size of a monotone function `f` at an interior point `x` of `D`. -/
noncomputable def jumpSize (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ) : ℝ :=
  sInf (f '' (D ∩ Set.Ioi x)) - sSup (f '' (D ∩ Set.Iio x))

/-- MathOverflow 477117 (Converse B): every null uncountable set `S ⊆ ℝ` is the image of an
increasing function on a bounded nondegenerate interval `D` with discontinuities on a dense
countable subset whose jump values sum to `volume D`. -/
theorem main :
    ∀ S : Set ℝ, volume S = 0 → ¬ S.Countable →
      ∃ (a b : ℝ), a < b ∧
      ∃ (D : Set ℝ), Set.Ioo a b ⊆ D ∧ D ⊆ Set.Icc a b ∧
      ∃ (f : ℝ → ℝ),
        MonotoneOn f D ∧
        (discontSet f D).Countable ∧
        D ⊆ closure (discontSet f D) ∧
        (∑' x : {x // x ∈ discontSet f D ∩ Set.Ioo a b},
          ENNReal.ofReal (jumpSize f D x.1)) = volume D ∧
        f '' D = S := by
  sorry

end OMA.S_mo_477117
