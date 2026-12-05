import Mathlib

/-!
For the 3 × 3 instance of the tridiagonal matrix in the question, with
successive off-diagonal entries a and b, the characteristic determinant is
x(x² − a² − b²). This gives the nonzero eigenvalues as ±√(a²+b²).

Source: https://mathoverflow.net/questions/214996
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_214996

open Matrix

theorem main : ∀ a b x : ℝ,
    (!![x, -a, 0; -a, x, -b; 0, -b, x] : Matrix (Fin 3) (Fin 3) ℝ).det =
      x * (x ^ 2 - a ^ 2 - b ^ 2) := by sorry

end OMA.S_mo_214996