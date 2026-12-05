import Mathlib
/-! # Center of a split unipotent group
https://mathoverflow.net/questions/278852

Explicit functor-of-points counterexample. The last coordinate is a central additive kernel with vector-group quotient. The center is a vector group geometrically (hence smooth, connected and killed by two), so also equals both other subgroups in the question. Its failure of affine-space parametrizability is tested by polynomial paths: in any affine space two rational points are joined by a line. A group filtered by additive groups is an affine space as a variety (successive additive torsors over affine space are trivial).
-/
namespace OMA.S_mo_278852
abbrev K := RatFunc (ZMod 2)
noncomputable abbrev s : K := RatFunc.X
abbrev V (R : Type*) := R × R × R × R
def P {R : Type*} [CommRing R] (c x y : R) := x^2+c*y^2+y
def op {R : Type*} [CommRing R] (c : R) (a b : V R) : V R := (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2+P c a.1 a.2.1*b.2.2.1)
open Polynomial
 theorem main :
 (∀ (R : Type) [CommRing R] [CharP R 2] (c : R),
 (∀ a b d : V R, op c (op c a b) d = op c a (op c b d)) ∧
 (∀ a : V R, op c 0 a = a ∧ op c a 0 = a ∧ ∃ b, op c a b = 0 ∧ op c b a = 0) ∧
 (∀ a : V R, (∀ b, op c a b = op c b a) ↔ P c a.1 a.2.1 = 0 ∧ a.2.2.1 = 0) ∧
 (∀ a b : V R, P c a.1 a.2.1 = 0 → op c a b = a+b) ∧
 (∀ r : R, r^2=c → ∀ x y : R, P c x y = 0 ↔ ∃ u, x=u+r*u^2 ∧ y=u^2)) ∧
 (∀ x y : K[X], P (C s) x y = 0 → x.natDegree = 0 ∧ y.natDegree = 0) ∧
 (∃ x y : K, P s x y = 0 ∧ y ≠ 0) := by sorry
end OMA.S_mo_278852
