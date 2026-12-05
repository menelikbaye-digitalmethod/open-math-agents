import Mathlib

/-!
# Nonnegative rational measures of polynomial regions

The question asks which real numbers occur as volumes of regions defined by
integer polynomial inequalities. Every nonnegative rational p/q occurs already
in one dimension: the inequalities x ≥ 0 and p - qx ≥ 0 define an interval of
length p/q, for integers p ≥ 0 and q > 0.

Source: https://mathoverflow.net/questions/408793
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_408793

theorem main : ∀ p q : ℤ, 0 ≤ p → 0 < q →
    MeasureTheory.volume {x : ℝ | 0 ≤ x ∧ 0 ≤ (p : ℝ) - (q : ℝ) * x} =
      ENNReal.ofReal ((p : ℝ) / q) := by sorry

end OMA.S_mo_408793