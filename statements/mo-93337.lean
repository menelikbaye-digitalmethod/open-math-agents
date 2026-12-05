import Mathlib

/-!
# Two symmetric matrices need not be simultaneously diagonalizable by congruence
The question suggests that one diagonal matrix and one symmetric matrix can
be simultaneously diagonalized by a real change of basis. For A = [[0,1],
[1,0]] and D = diag(1,-1), writing P = [[a,b],[c,d]], the two equations
below are exactly the vanishing of the off-diagonal entries of PᵀAP and
PᵀDP. They force det P = 0, so no such change of basis exists.

Source: https://mathoverflow.net/questions/93337
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_93337

theorem main : ∀ a b c d : ℝ, a*b = c*d → a*d+b*c = 0 → a*d-b*c = 0 := by sorry

end OMA.S_mo_93337