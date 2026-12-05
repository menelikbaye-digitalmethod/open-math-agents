import Mathlib
/-! # Higher order invariant differential operators in manifolds with a connection
https://mathoverflow.net/questions/490023

Use the derivation description of vector fields on the algebra of smooth scalar
functions. The identities are algebraic and apply over any real function algebra.
-/
namespace OMA.S_mo_490023
variable (A : Type*) [CommRing A] [Algebra ℝ A]
abbrev VF := Derivation ℝ A A
structure Connection where
  nab : VF A → VF A → VF A
  addLeft : ∀ u v w, nab (u+v) w = nab u w + nab v w
  addRight : ∀ u v w, nab u (v+w) = nab u v + nab u w
  smulLeft : ∀ (g : A) u v, nab (g • u) v = g • nab u v
  leib : ∀ u (g : A) v, nab u (g • v) = u g • v + g • nab u v
variable {A} (c : Connection A)
def d2 (u v : VF A) (f : A) := u (v f) - c.nab u v f
def d3 (u v w : VF A) (f : A) := u (d2 c v w f) - d2 c (c.nab u v) w f - d2 c v (c.nab u w) f
def d4 (u v w x : VF A) (f : A) := u (d3 c v w x f) - d3 c (c.nab u v) w x f - d3 c v (c.nab u w) x f - d3 c v w (c.nab u x) f
noncomputable def torsion (u v : VF A) := c.nab u v - c.nab v u - ⁅u,v⁆
noncomputable def curvature (u v w : VF A) := c.nab u (c.nab v w) - c.nab v (c.nab u w) - c.nab ⁅u,v⁆ w

theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℝ A] (c : Connection A) (u v w x : VF A) (g f : A),
    d2 c (u+w) v f = d2 c u v f + d2 c w v f ∧
    d2 c u (v+w) f = d2 c u v f + d2 c u w f ∧
    d2 c (g • u) v f = g * d2 c u v f ∧ d2 c u (g • v) f = g * d2 c u v f ∧
    (let t := -torsion c u v; let r := fun z => -curvature c u v z;
     d2 c u v f - d2 c v u f = t f ∧
     d3 c u v w f - d3 c v u w f - d2 c t w f = r w f ∧
     d4 c u v w x f - d4 c v u w x f - d3 c t w x f - d2 c (r w) x f - d2 c w (r x) f = 0) := by sorry
end OMA.S_mo_490023
