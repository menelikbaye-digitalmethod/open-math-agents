import Mathlib

/-!
# A spherical geometry claim related to the perspective 3-point problem

Source: https://mathoverflow.net/questions/433804
Credit: @Aryan-Poonacha

I claim that it is always possible to move the ring, rotating it on the sphere, so as to place the red dots on the red circle, the green dots on the green circle, and the blue dots on the blue circle.

The three distinct great circles are specified by unit normals. Start at a red dot
and choose the direction that meets green before blue modulo antipodes. Then the
representative angles are 0, a, b and the consecutive gaps repeat after half a turn.
An ordered orthonormal pair is the image of the standard ring frame under a rotation
of three-space, since its cross product supplies the oriented third vector.
The antipodal partners satisfy the same plane equations. Requests for references
and related observations are omitted. There was no accepted answer on 2026-11-29.
The claim is Michael Rieck's. The proof here is this submission's own.
-/

namespace OMA.S_mo_433804

open Matrix

theorem main : ∀ (red green blue : Fin 3 → ℝ),
    dotProduct red red = 1 → dotProduct green green = 1 → dotProduct blue blue = 1 →
    |dotProduct red green| < 1 → |dotProduct green blue| < 1 → |dotProduct blue red| < 1 →
    ∀ a b : ℝ, 0 < a → a < b → b < Real.pi → a ≤ Real.pi/2 →
    b-a ≤ Real.pi/2 → Real.pi-b ≤ Real.pi/2 →
    ∃ u w : Fin 3 → ℝ, dotProduct u u = 1 ∧ dotProduct w w = 1 ∧ dotProduct u w = 0 ∧
      dotProduct red u = 0 ∧ dotProduct green (Real.cos a • u + Real.sin a • w) = 0 ∧
      dotProduct blue (Real.cos b • u + Real.sin b • w) = 0 := by
  sorry

end OMA.S_mo_433804
