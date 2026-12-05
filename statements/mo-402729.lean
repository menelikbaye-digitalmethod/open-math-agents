import Mathlib
/-! # Anticommutation of convolution products on trace class operators of quantum groups
https://mathoverflow.net/questions/402729

Finite classical groups, in the point basis of ℓ²(G). A trace-class functional
is represented by its coefficients on matrix entries (the transpose of its density).
The left regular unitary permutes (a,b) to (a,ab); the dual left regular
unitary is the flipped inverse. Pullback along a permutation on both matrix
indices is conjugation by its unitary. -/
namespace OMA.S_mo_402729
abbrev TC (G : Type) := Matrix G G ℂ
def W {G : Type} [Group G] (p : G × G) : G × G := (p.1, p.1 * p.2)
def dualW {G : Type} [Group G] (p : G × G) : G × G := (p.2⁻¹ * p.1, p.2)
noncomputable def delta {G : Type} [DecidableEq G] (U : G × G → G × G) (T : TC G) (p q : G × G) : ℂ := if (U p).1 = (U q).1 then T (U p).2 (U q).2 else 0
noncomputable def conv {G : Type} [Fintype G] [DecidableEq G] (U : G × G → G × G) (f g : TC G) : TC G := fun i j => ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c d * delta U (fun x y => if x = i ∧ y = j then 1 else 0) (a,c) (b,d)
theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (f g h : TC G), conv dualW f (conv W g h) = conv W g (conv dualW f h) := by sorry
end OMA.S_mo_402729
