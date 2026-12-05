import Mathlib

/-!
# Almost homogeneous functions
A nonhomogeneous example already exists between the real Banach lines. In fact
the same example works for every strictly positive error tolerance.

Source: https://mathoverflow.net/questions/296921
-/

namespace OMA.S_mo_296921


theorem main : ∃ T : ℝ → ℝ, (∃ a u : ℝ, T (a * u) ≠ a * T u) ∧
    ∀ N : ℝ, 0 < N → ∀ a u : ℝ, ∃ v : ℝ,
      max ‖a * u - v‖ ‖a * T u - T v‖ ≤ N := by sorry

end OMA.S_mo_296921
