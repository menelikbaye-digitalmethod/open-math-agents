import Mathlib

/-! # Self-similarity of Riemann's "non-differentiable" function
Source: https://mathoverflow.net/questions/83311
-/

namespace OMA.S_mo_83311

/-- The boundary power series has an exact quarter-turn/angle-quadrupling
renormalization. In the second identity the two opposite arcs are combined
with their base values subtracted. -/
theorem main :
    let f : ℂ → ℂ := fun z => ∑' n : ℕ, z ^ (n ^ 2) / (n : ℂ) ^ 2
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      f (-z) + f z = (1 / 2 : ℂ) * f (z ^ 4) ∧
      f (Complex.I * z) = Complex.I * f z + (1 - Complex.I) / 4 * f (z ^ 4) ∧
      (f z - f 1) + (f (-z) - f (-1)) = (1 / 2 : ℂ) * (f (z ^ 4) - f 1) := by
  sorry

end OMA.S_mo_83311
