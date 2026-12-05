import Mathlib
/-! # Divided power structure on Hochschild cohomology?
https://mathoverflow.net/questions/245483

We test the necessary divided-square identity on the cocommutative Hopf algebras
F₂[G]. Normalized Hochschild cochains are specified on tuples of group basis
elements, and vanish on tuples containing the identity. In characteristic two
all Hochschild differential signs are plus. The cup square of a degree-two
class must be zero since it is twice its second divided power.
-/
namespace OMA.S_mo_245483
abbrev A (G : Type) [Group G] := MonoidAlgebra (ZMod 2) G
noncomputable def e {G : Type} [Group G] (g : G) : A G := MonoidAlgebra.single g 1
theorem main : ∀ (G : Type) [Group G] (f : G → G → A G),
    (∀ a, f 1 a = 0 ∧ f a 1 = 0) →
    (∀ a b c, e a * f b c + f (a*b) c + f a (b*c) + f a b * e c = 0) →
    ∃ h : G → G → G → A G, (∀ a b, h 1 a b = 0 ∧ h a 1 b = 0 ∧ h a b 1 = 0) ∧
      ∀ a b c d, f a b * f c d = e a * h b c d + h (a*b) c d + h a (b*c) d + h a b (c*d) + h a b c * e d := by sorry
end OMA.S_mo_245483
