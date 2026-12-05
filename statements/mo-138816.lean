import Mathlib

/-!
# Ryff's theorem for decreasing rearrangements on `[0, 1]`

For a continuous function `f : ℝ → ℝ` on `[0, 1]`, define its decreasing rearrangement `f*` on
`[0, 1]` by
`f*(s) = inf {y ∈ f '' [0, 1] | volume {t ∈ [0, 1] | y < f t} ≤ s}`.
Ryff's theorem states that there exists a Lebesgue measure-preserving map `φ : [0, 1] → [0, 1]`
such that `f x = f*(φ x)` for every `x ∈ [0, 1]`.

Reference: MathOverflow 138816 (John V. Ryff, Measure preserving transformations and
rearrangements, J. Math. Anal. Appl. 31 (1970), 449-458).
-/

open MeasureTheory

namespace OMA.S_mo_138816

/-- The decreasing rearrangement of `f` on `[0, 1]`. -/
noncomputable def decreasingRearrangement (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ f '' Set.Icc 0 1 ∧
    (volume {t ∈ Set.Icc (0 : ℝ) 1 | y < f t}).toReal ≤ s}

theorem main :
    ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      ∃ φ : ℝ → ℝ,
        MeasurePreserving φ (volume.restrict (Set.Icc 0 1)) (volume.restrict (Set.Icc 0 1)) ∧
        Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) ∧
        ∀ x ∈ Set.Icc 0 1, f x = decreasingRearrangement f (φ x) := by
  sorry

end OMA.S_mo_138816
