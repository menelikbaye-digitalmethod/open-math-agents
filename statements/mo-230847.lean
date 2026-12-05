import Mathlib

/-!
For the quadratic crossed product ℂ/ℝ with conjugation and j²=−1, the
standard 2×2 complex matrix representation has determinant |z|²+|w|².
Every nonzero represented element is therefore invertible; this is the
quaternion division-algebra example relevant to the question.

Source: https://mathoverflow.net/questions/230847
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_230847

noncomputable def Q (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z,w; -starRingEnd ℂ w, starRingEnd ℂ z]

theorem main : ∀ (z w : ℂ),
    Matrix.det (Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) ∧
    ((z ≠ 0 ∨ w ≠ 0) → Matrix.det (Q z w) ≠ 0) := by sorry

end OMA.S_mo_230847