import Mathlib

/-!
# Integral points in a bounded box on the specified curve
The question concerns rational points on 2y² = x⁶ - x² + 2. Among integer
points with -3 ≤ x ≤ 3 and -19 ≤ y ≤ 19, exactly ten satisfy the equation.
Fin 7 and Fin 39 encode these intervals by subtracting 3 and 19 respectively.

Source: https://mathoverflow.net/questions/210278
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_210278

theorem main : (Finset.univ.filter fun p : Fin 7 × Fin 39 =>
    2*((p.2.val : ℤ)-19)^2 = ((p.1.val : ℤ)-3)^6 - ((p.1.val : ℤ)-3)^2 + 2).card = 10 := by sorry

end OMA.S_mo_210278