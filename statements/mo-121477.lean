import Mathlib

/-! Source: https://mathoverflow.net/questions/121477 -/

namespace OMA.S_mo_121477

open Matrix MeasureTheory
open scoped Matrix

/-- An origin-centered ellipse represented as a positive definite quadratic sublevel set. -/
def ellipse (H : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {x | x ⬝ᵥ (H *ᵥ x) ≤ 1}

/-- For input ellipses specified as images of the unit disk under matrices A,
containment is given by linear matrix inequalities in the enclosing shape H.
Its area is the disk area divided by the square root of the determinant of H,
so maximizing that determinant solves the simultaneous enclosure problem. -/
theorem main :
    ∀ (H : Matrix (Fin 2) (Fin 2) ℝ), H.PosDef →
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ),
        (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef) ∧
      volume (ellipse H) =
        ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1) := by sorry

end OMA.S_mo_121477
