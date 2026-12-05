import Mathlib

/-!
# OEIS A256965: decimal expansion of sqrt(2) + sqrt(3/2), the opaque square constant

Source: https://oeis.org/A256965
Credit: Sudharsan Rajendiran

The entry records that `√2 + √(3/2) = 2.6389...` is the conjectured minimal length of a fence
ensuring privacy of a square garden (the opaque square problem; Kawohl, Finch section 8.11): a
fence for the unit square is a set `E` in the plane meeting every straight line that meets the
square, and the conjecture is that the least possible length of such a fence is `√2 + √(3/2)`.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`; the garden is the closed unit square
`[0,1]^2`; a line is an affine subspace whose direction has dimension `1`; the fence `E` may be any
subset of the plane (not necessarily inside the square), and its length is its one-dimensional
Hausdorff measure `μH[1] E` (which is the usual length for finite unions of segments and curves).
The statement says that `√2 + √(3/2)` is the least element of the set of lengths of fences.
-/

namespace OMA.S_oeis_a256965

open MeasureTheory

/-- The plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The closed unit square `[0,1]^2`. -/
def square : Set P := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- `E` is a fence (opaque set) for the unit square: every line meeting the square meets `E`. -/
def IsFence (E : Set P) : Prop :=
  ∀ L : AffineSubspace ℝ P, Module.finrank ℝ L.direction = 1 →
    ((L : Set P) ∩ square).Nonempty → ((L : Set P) ∩ E).Nonempty

/-- The minimal length of a fence ensuring privacy of the unit square is `√2 + √(3/2)`. -/
theorem main :
    IsLeast {m : ENNReal | ∃ E : Set P, IsFence E ∧ μH[1] E = m}
      (ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2))) := by
  sorry

end OMA.S_oeis_a256965
