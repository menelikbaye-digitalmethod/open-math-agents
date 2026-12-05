import Mathlib
/-! # Rationality of the generalized Kummer threefold in characteristic 3
https://mathoverflow.net/questions/319437

Explicit mutually inverse rational maps on open subsets of the displayed quotient
model and affine three-space, with nonvanishing conditions specifying their domains.
-/
namespace OMA.S_mo_319437
structure Params (K : Type*) where
  a : K
  b : K
  w : K
structure Point (K : Type*) where
  y : K
  z : K
  r : K
  t : K
  s : K
variable {K : Type*} [Field K]
def Model (p : Point K) := p.y^2-p.z^2=p.t^3-p.t ∧ p.y^2-p.r^2=p.s^3-p.s
def c (q : Params K) := (q.a-q.b)⁻¹
def A (q : Params K) := q.a^3-q.b^3*q.w^2
def B (q : Params K) := 2*c q*(q.a^3-q.b^3*q.w)+1-q.w
def h (q : Params K) := -B q/A q
def U (q : Params K) := c q+h q
def V (q : Params K) := c q+q.w*h q
def Y (q : Params K) := (q.a^3*(U q)^2+U q-q.a)/2
def forward (q : Params K) : Point K := ⟨Y q,Y q-U q,Y q-V q,q.a*U q,q.b*V q⟩
def good (q : Params K) := q.a ≠ q.b ∧ A q ≠ 0 ∧ h q ≠ 0 ∧ U q ≠ 0 ∧ V q ≠ 0
def u (p : Point K) := p.y-p.z
def v (p : Point K) := p.y-p.r
def alpha (p : Point K) := p.t/u p
def beta (p : Point K) := p.s/v p
def gamma (p : Point K) := (alpha p-beta p)⁻¹
def inverse (p : Point K) : Params K := ⟨alpha p,beta p,(v p-gamma p)/(u p-gamma p)⟩
def regular (p : Point K) := u p ≠ 0 ∧ v p ≠ 0 ∧ alpha p ≠ beta p ∧ u p ≠ gamma p ∧ A (inverse p) ≠ 0
theorem main : ∀ (K : Type*) [Field K] [CharP K 3],
  (∃ q : Params K, good q) ∧
  (∀ q : Params K, good q → Model (forward q) ∧ regular (forward q) ∧ inverse (forward q) = q) ∧
  (∀ p : Point K, Model p → regular p → good (inverse p) ∧ forward (inverse p) = p) := by sorry
end OMA.S_mo_319437
