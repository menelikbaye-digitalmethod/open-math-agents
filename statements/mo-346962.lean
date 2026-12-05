import Mathlib

/-!
# A real matrix that cannot be symmetrized by similarity

The real 2×2 rotation matrix T = [[0,-1],[1,0]] is banded, but it is not
similar over ℝ to a symmetric matrix. This gives an explicit obstruction
for the question's unrestricted pentadiagonal-symmetrization problem. The
example does not satisfy the later positive off-diagonal-product condition.

Source: https://mathoverflow.net/questions/346962
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_346962

def T : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem main : ∀ P Q S : Matrix (Fin 2) (Fin 2) ℝ,
    P * Q = 1 → Q * P = 1 → S.transpose = S → S = Q * T * P → False := by sorry

end OMA.S_mo_346962