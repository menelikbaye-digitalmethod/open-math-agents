import Mathlib

/-!
# Positive norm–spectral-radius gap for bounded operators

Source: https://mathoverflow.net/questions/468368
Credit: @marcusbuffett

The gap is positive exactly when at least one positive power has operator
norm strictly below the corresponding power of the original norm.
-/

namespace OMA.S_mo_468368

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H),
      0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔
        ∃ n : ℕ, 0 < n ∧ ‖A ^ n‖ < ‖A‖ ^ n := by sorry

end OMA.S_mo_468368
