import Mathlib

/-!
# Weak diagonal dominance does not guarantee an inverse
The question asks about the inverse of a matrix with diagonal 1,
nonpositive off-diagonal entries and weak diagonal dominance. The displayed
2 by 2 matrix satisfies all these hypotheses but has determinant zero.

Source: https://mathoverflow.net/questions/408619
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_408619

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

theorem main : (∀ i, A i i = 1) ∧
    (∀ i j, i ≠ j → A i j ≤ 0) ∧
    (∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |A i j|) ≤ A i i) ∧
    A.det = 0 := by sorry

end OMA.S_mo_408619