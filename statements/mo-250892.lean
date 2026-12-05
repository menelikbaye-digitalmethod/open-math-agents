import Mathlib

/-!
# A counterexample to a proposed equality condition

Take A = B = diag(4,3,2,1), Q₁ = I and Q₂ = diag(1,1,-1,-1).
Both Qs are orthogonal and diagonalize A and B, and tr(Q₁Q₂ᵀ) = 0.
Nevertheless A+B has ordered eigenvalues 8,6,4,2, so the two sides of
the question's inequality are 14 and 10: equality does not follow from
the stated trace condition. We verify the explicit matrix identities and
arithmetic; the diagonal eigenvalue interpretation is stated in prose.

Source: https://mathoverflow.net/questions/250892
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_250892

def A : Matrix (Fin 4) (Fin 4) ℝ := !![4,0,0,0; 0,3,0,0; 0,0,2,0; 0,0,0,1]
def Q : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
def D : Matrix (Fin 4) (Fin 4) ℝ := !![8,0,0,0; 0,6,0,0; 0,0,4,0; 0,0,0,2]

theorem main : Q * Q.transpose = 1 ∧ Q * A * Q.transpose = A ∧
    Q.trace = 0 ∧ A + A = D ∧ (4 + 4 + 1 + 1 : ℝ) < 8 + 6 := by sorry

end OMA.S_mo_250892