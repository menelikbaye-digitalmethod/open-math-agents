import Mathlib
/-! # Some questions about Hitchin's self-duality paper
Source: https://mathoverflow.net/questions/356752

Local-frame formulation at an arbitrary point and arbitrary pair of tangent
vectors. Cx,Cy,dC are the connection form on the rank-two bundle and its
exterior derivative. ax,ay,da are those of the line bundle. The determinant
connection has form tr C and derivative tr dC. Fixing it leaves the
trace-free connection A = C - (tr C)/2 I. Its curvature is computed below,
not assumed. The tensor product L* ⊗ V has connection B = C - a I;
this is a tensor product, not a pullback. Degrees use the curvature/area
normalization of the question.
-/
namespace OMA.S_mo_356752
theorem main :
 ∀ (Cx Cy dC : Matrix (Fin 2) (Fin 2) ℂ)
 (ax ay da omega : ℂ) (degL degV : ℤ),
 da = (degL : ℂ) * omega →
 dC.trace = (degV : ℂ) * omega →
 let Ax := Cx - (Cx.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
 let Ay := Cy - (Cy.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
 let FA := dC - (dC.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Ax * Ay - Ay * Ax)
 let Bx := Cx - ax • (1 : Matrix (Fin 2) (Fin 2) ℂ)
 let By := Cy - ay • (1 : Matrix (Fin 2) (Fin 2) ℂ)
 let FB := dC - da • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Bx * By - By * Bx)
 FA.trace = 0 ∧
 FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) ∧
 ∀ s : Fin 2 → ℂ, FB.mulVec s = FA.mulVec s - ((degL : ℂ) * omega) • s + ((degV : ℂ) / 2 * omega) • s := by sorry
end OMA.S_mo_356752
