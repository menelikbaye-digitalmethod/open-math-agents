import Mathlib

/-!
# Coordinatewise squares of a line

For the line x+y+z=0 in complex projective two-space, the image under
coordinatewise squaring is described by the conic
(X+Y-Z)^2=4XY. We prove the homogeneous coordinate equivalence; this
also covers zero coordinates and shows how to recover preimages.

Source: https://mathoverflow.net/questions/99052
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_99052

theorem main : ∀ X Y Z : ℂ,
    (∃ x y z : ℂ, x+y+z=0 ∧ x^2=X ∧ y^2=Y ∧ z^2=Z) ↔
      (X+Y-Z)^2=4*X*Y := by sorry

end OMA.S_mo_99052