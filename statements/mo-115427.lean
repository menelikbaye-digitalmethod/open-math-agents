import Mathlib

/-!
# PDE with the Jacobian determinant

Source: https://mathoverflow.net/questions/115427 (Tintin, CC BY-SA 3.0)
Lean formalization: @ANaka

Compactly supported smooth functions on an open set are represented by their
smooth extensions by zero to the ambient Euclidean space. The support of the
solution is required to remain compactly contained in the same open set.
-/

namespace OMA.S_mo_115427

open MeasureTheory
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Every zero-integral smooth test function is a Jacobian determinant of a
smooth vector-valued test function on the same open connected domain. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ U : Set (Space n), IsOpen U → IsConnected U →
      ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ U → (∫ x in U, f x) = 0 →
        ∃ u : Space n → Space n, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
          tsupport u ⊆ U ∧
          ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x := by
  sorry

end OMA.S_mo_115427
