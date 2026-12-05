import Mathlib

/-!
# A noncommuting full-rank and low-rank pair

The question considers symmetric real matrices A and B where A has full
rank, B has low rank, and AB ≠ BA. This supplies an explicit two-dimensional
example. Its B is nonzero with determinant zero, hence has rank one.

Source: https://mathoverflow.net/questions/186500
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_186500

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 0,2]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1,1; 1,1]

theorem main : A.transpose = A ∧ B.transpose = B ∧
    A.det = 2 ∧ B.det = 0 ∧ B ≠ 0 ∧ A*B ≠ B*A := by sorry

end OMA.S_mo_186500