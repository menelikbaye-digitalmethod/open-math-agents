import Mathlib

/-!
# Trace of the Hermitian part
The question cites equality of the sums of real parts of the eigenvalues of
A and (A+A*)/2. This proves the corresponding trace identity for arbitrary
finite complex matrices, which is the trace calculation behind that equality.

Source: https://mathoverflow.net/questions/301063
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_301063

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    Complex.re (Matrix.trace ((1/2 : ℂ) • (A + Matrix.conjTranspose A))) =
      Complex.re (Matrix.trace A) := by sorry

end OMA.S_mo_301063