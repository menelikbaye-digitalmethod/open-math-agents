import Mathlib
/-! # Bézout and products in algebraic groups
https://mathoverflow.net/questions/312671

In UT(4) the line V has direction E12+E34. For a generic conjugator g
(g23 nonzero), use the affine three-space I+xN+yM+zNM, where M=gNg⁻¹.
These are affine linear coordinates, so preserve ordinary degree. -/
namespace OMA.S_mo_312671
abbrev U := Matrix (Fin 4) (Fin 4) ℂ
def ut (a b c d e f : ℂ) : U := !![1,a,d,f;0,1,b,e;0,0,1,c;0,0,0,1]
def v (x : ℂ) := ut x 0 x 0 0 0
def w (b k y : ℂ) := ut y 0 y (-b*y) (b*y) (k*y)
def chart (b k x y z : ℂ) := ut (x+y) 0 (x+y) (-b*y) (b*y) (k*y+b*z)
noncomputable def eqn : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
theorem main : ∀ a b c d e f : ℂ, b ≠ 0 → let g := ut a b c d e f; let k := b*c-e+d;
    (∀ t, g * v t = w b k t * g) ∧ (∀ t, w b k t * w b k (-t) = 1) ∧
    Function.Injective (fun p : ℂ × ℂ × ℂ => chart b k p.1 p.2.1 p.2.2) ∧
    {m | ∃ s t, v s * w b k (-t) = m} = {m | ∃ x y z : ℂ, MvPolynomial.eval ![x,y,z] eqn = 0 ∧ chart b k x y z = m} ∧
    (∀ x y, Set.range v ∩ (fun h => chart b k x y (x*y) * h) '' Set.range (w b k) = {v x}) ∧
    ¬ (1 * eqn.totalDegree ≤ 1 * 1) := by sorry
end OMA.S_mo_312671
