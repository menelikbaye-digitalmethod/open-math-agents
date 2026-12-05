import Mathlib

/-!
# The two-point covariance-matrix calculation

In the two-point case of the question, write r for the off-diagonal kernel
value. For 0 ≤ r < 1, the displayed matrix is a right inverse and the sum of
its four entries is 2/(1+r), hence at most 2. A positive RBF kernel value for
two distinct points satisfies these inequalities. The higher-dimensional
optimization is not addressed.

Source: https://mathoverflow.net/questions/402575
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open Matrix
namespace OMA.S_mo_402575

theorem main : ∀ r : ℝ, 0 ≤ r → r < 1 →
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1,r; r,1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)]
  K*J = 1 ∧ (∑ i, ∑ j, J i j) = 2/(1+r) ∧ (∑ i, ∑ j, J i j) ≤ 2 := by sorry

end OMA.S_mo_402575