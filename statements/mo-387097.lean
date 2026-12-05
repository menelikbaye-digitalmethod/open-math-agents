import Mathlib
/-!
Source: https://mathoverflow.net/questions/387097
Formalization: AI-generated with Codex, submitted by @Genbox.
For f = 0 and squared parameters 1, 4, 8, the displayed map has the
following differential. Its Gram-matrix trace differs from the sum of the
claimed squared singular values, so the displayed example needs a correction.
This does not address the classification question.
-/
namespace OMA.S_mo_387097
theorem main :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      !![2, 0, 0; 0, 2, Real.sqrt 3 / 4; 0, 0, Real.sqrt 2]
    Matrix.trace (Matrix.transpose A * A) ≠ 1^2 + 2^2 + (Real.sqrt 8)^2 := by
  sorry
end OMA.S_mo_387097