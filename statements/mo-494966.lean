import Mathlib
/-! # Derived fiber product and exterior powers of excess bundle
https://mathoverflow.net/questions/494966

Graph versus zero section of (x²,xy,y²). In the Koszul complex,
S gives degree-one cycles in syzygy coordinates; B writes degree-two boundaries in
those coordinates. K is the degree-three differential (up to sign). The last clauses
exhibit a nonzero alternating form on H₁ with values in the residue field, whereas
ker B = im K says H₂ = 0. Hence H₂ cannot be the exterior square of H₁.
-/
noncomputable section
namespace OMA.S_mo_494966
abbrev R := Polynomial (Polynomial ℚ)
def x : R := Polynomial.X
def y : R := Polynomial.C Polynomial.X
def eps (p : R) : ℚ := (p.eval 0).eval 0
def S (u : R × R) : R × R × R := (y*u.1,-x*u.1+y*u.2,-x*u.2)
def B (a b c : R) : R × R := (x*a+y*b,x*b+y*c)
def K (t : R) : R × R × R := (y^2*t,-x*y*t,x^2*t)
def D (u v : R × R) : ℚ := eps (u.1*v.2-u.2*v.1)
theorem main : Function.Injective S ∧
 (∀ a b c : R, x^2*a+x*y*b+y^2*c=0 ↔ ∃ u, S u=(a,b,c)) ∧
 (∀ a b c : R, S (B a b c)=(x*y*a+y^2*b,-x^2*a+y^2*c,-x^2*b-x*y*c)) ∧
 (∀ a b c : R, B a b c=0 ↔ ∃ t, K t=(a,b,c)) ∧
 (∀ u v a b c, D (u+B a b c) v=D u v) ∧
 (∀ u v w, D (u+v) w=D u w+D v w) ∧
 (∀ (r : R) u v, D (r • u) v=eps r*D u v) ∧
 (∀ u v, D u v= -D v u) ∧ (∀ u, D u u=0) ∧ D (1,0) (0,1)=1 := by sorry
end OMA.S_mo_494966
