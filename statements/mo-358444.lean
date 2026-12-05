import Mathlib

/-!
# The zero specialization of the three-site return matrix

Source: https://mathoverflow.net/questions/358444/algebraic-property-of-a-transition-matrix

On the three sites in the question, the potential kernel multiplied by the
parameter has off-diagonal entries t, 4, and 8 - t. Its restriction to
zero-sum vectors is already invertible at t = 0. The correction to the
identity in the return matrix is t times the lifted inverse of this restriction.
-/

open Matrix

namespace OMA.S_mo_358444

def denominator (t : ℚ) : ℚ := -t ^ 2 + 8 * t - 4

def transition (t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  (denominator t)⁻¹ •
    !![-t ^ 2 / 2 + 4 * t - 4, -t ^ 2 / 2 + 3 * t, t;
       -t ^ 2 / 2 + 3 * t, -t ^ 2 + 6 * t - 4, t ^ 2 / 2 - t;
       t, t ^ 2 / 2 - t, -3 * t ^ 2 / 2 + 8 * t - 4]

def basis : Matrix (Fin 3) (Fin 2) ℚ := !![-1, -1; 1, 0; 0, 1]

def scaledPotential (t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, t, 4; t, 0, 8 - t; 4, 8 - t, 0]

def restriction (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  basisᵀ * scaledPotential t * basis

theorem main :
    (restriction 0).det ≠ 0 ∧
    (∀ t : ℚ, denominator t ≠ 0 →
      transition t = 1 + t • (basis * (restriction t)⁻¹ * basisᵀ)) ∧
    transition 0 = 1 := by
  sorry

end OMA.S_mo_358444
