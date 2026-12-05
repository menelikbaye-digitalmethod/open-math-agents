import Mathlib
/-! # Rotation number of perturbated equation
https://mathoverflow.net/questions/135164 -/
namespace OMA.S_mo_135164
/-- The normalized lifted period map, specified by its solution arcs in radians. -/
def IsPeriodMap (a b e : ℝ) (P : CircleDeg1Lift) : Prop :=
  ∀ u : ℝ, ∃ x : ℝ → ℝ, x 0 = 2 * Real.pi * u ∧ x (2 * Real.pi) = 2 * Real.pi * P u ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt x (a + b * Real.sin t + Real.sin (x t) + e * Real.sin (2 * x t)) t

theorem main : ∀ (a b e : ℝ) (L P U : CircleDeg1Lift), IsPeriodMap (a - |e|) b 0 L → IsPeriodMap a b e P → IsPeriodMap (a + |e|) b 0 U → L.translationNumber ≤ P.translationNumber ∧ P.translationNumber ≤ U.translationNumber := by sorry
end OMA.S_mo_135164
