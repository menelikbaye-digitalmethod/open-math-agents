import Mathlib

/-!
# Irrationality of the integral

Source: https://mathoverflow.net/questions/129710 (Zurab Silagadze)
Credit: @avatarneil
-/

namespace OMA.S_mo_129710

theorem main : ∃ t : ℚ, |t| < 1 / 10 ∧
    Irrational ((1 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..(Real.pi * (t : ℝ)),
      Real.arccos (Real.sin s / (1 + 2 * Real.sin s))) := by
  sorry

end OMA.S_mo_129710
