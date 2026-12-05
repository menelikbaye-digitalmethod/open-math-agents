import Mathlib
/-! # Twisted spin-bordism invariant and a possible Postnikov square from d=2 to d=5
https://mathoverflow.net/questions/323152

Disproof of the order-sixteen proposal using the inhomogeneous bar cochains
for BC8 with trivial Z/16 coefficients. The given bordism coordinates are used.
Evaluation of cohomology on any fixed bordism element is additive and kills
coboundaries; even these necessary properties obstruct the proposed invariant.
-/
namespace OMA.S_mo_323152
abbrev G := ZMod 8
abbrev A := ZMod 16
abbrev C4 := G → G → G → G → A
abbrev C5 := G → G → G → G → G → A
def delta (h : C4) : C5 := fun a b c d e => h b c d e - h (a+b) c d e + h a (b+c) d e - h a b (c+d) e + h a b c (d+e) - h a b c d
def closed (f : C5) : Prop := ∀ x a b c d e, f a b c d e - f (x+a) b c d e + f x (a+b) c d e - f x a (b+c) d e + f x a b (c+d) e - f x a b c (d+e) + f x a b c d = 0
abbrev Bord := ZMod 32 × ZMod 2
/-- No degree-five ordinary class can give the reduction modulo sixteen of a
primitive order-thirty-two bordism character. In particular a Postnikov square
with the proposed source and target cannot do so. -/
theorem main : ∀ (X : Bord →+ ZMod 32), Function.Surjective X →
 ¬ ∃ (f : C5) (E : Bord → C5 → A), closed f ∧
 (∀ g u v, closed u → closed v → E g (u+v) = E g u + E g v) ∧
 (∀ g h, E g (delta h) = 0) ∧ (∀ g, E g f = (X g).cast) := by sorry
end OMA.S_mo_323152
