import Mathlib

/-!
# Quaternionic multiplication scales squared length
The question mentions quaternionic multiplication as a construction of
similarities of the integer lattice. This is the norm identity for the
corresponding four-coordinate map on ℤ⁴.

Source: https://mathoverflow.net/questions/371731
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_371731

theorem main : ∀ a b c d x y z w : ℤ,
    (a*x-b*y-c*z-d*w)^2 + (a*y+b*x+c*w-d*z)^2 +
    (a*z-b*w+c*x+d*y)^2 + (a*w+b*z-c*y+d*x)^2 =
      (a^2+b^2+c^2+d^2)*(x^2+y^2+z^2+w^2) := by sorry

end OMA.S_mo_371731