import Mathlib
/-! # Irreducibility of linear intersection?
https://mathoverflow.net/questions/225190

Test the proposed implication on the smooth closed graph (x,y,xy,y²), isomorphic
by projection to the affine plane. Use the standard open Grassmann chart of
planes (x,y,ax+by,cx+dy). Graph projection identifies the sections with the
closed sets below. For affine algebraic sets over C positive dimension is
equivalent to infinitude. Generic irreducibility implies density, hence must
hold somewhere in every nonempty relative principal open of this chart.
-/
namespace OMA.S_mo_225190
abbrev P := MvPolynomial (Fin 2) ℂ
def sectionSet (a b c d : ℂ) : Set (ℂ × ℂ) := {p | p.1*p.2 = a*p.1+b*p.2 ∧ p.2^2 = c*p.1+d*p.2}
def vanishes (S : Set (ℂ × ℂ)) (f : P) := ∀ p ∈ S, MvPolynomial.eval ![p.1,p.2] f = 0
def irred (S : Set (ℂ × ℂ)) := S.Nonempty ∧ ∀ f g : P, vanishes S (f*g) → vanishes S f ∨ vanishes S g
theorem main : (∃ a b c d, (sectionSet a b c d).Infinite ∧ irred (sectionSet a b c d)) → ∀ F : MvPolynomial (Fin 4) ℂ, (∃ a b c d, (sectionSet a b c d).Infinite ∧ MvPolynomial.eval ![a,b,c,d] F ≠ 0) → ∃ a b c d, (sectionSet a b c d).Infinite ∧ MvPolynomial.eval ![a,b,c,d] F ≠ 0 ∧ irred (sectionSet a b c d) := by sorry
end OMA.S_mo_225190
