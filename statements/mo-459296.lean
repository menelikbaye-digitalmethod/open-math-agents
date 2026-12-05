import Mathlib

/-!
# The Golden–Thompson gap has no positive lower bound from the commutator alone

Source: https://mathoverflow.net/questions/459296

Every nonzero real skew-symmetric commutator of order two can be held fixed
while the ratio of the two traces in the Golden–Thompson inequality is
smaller than one plus any prescribed positive error.
Real symmetric inputs are Hermitian inputs after scalar extension, so this
rules out a positive bound depending only on the commutator.
-/

namespace OMA.S_mo_459296

open scoped Matrix

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

theorem main : ∀ γ : ℝ, γ ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ A B : Mat₂,
      A.IsSymm ∧ B.IsSymm ∧ A * B - B * A = !![0, 2 * γ; -2 * γ, 0] ∧
      0 < (NormedSpace.exp (A + B)).trace ∧
      (NormedSpace.exp A * NormedSpace.exp B).trace <
        (1 + ε) * (NormedSpace.exp (A + B)).trace := by
  sorry

end OMA.S_mo_459296
