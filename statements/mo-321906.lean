import Mathlib

/-! # ω-categorical algebra
Source: https://mathoverflow.net/questions/321906

Consider the walking arrow `0 ⟶ 1` as a strict ω-category by adjoining
only identities above dimension one. The three coordinates of its positive
chain groups are the iterated identities on the two vertices and the arrow
(in dimension one these are the two identity arrows and the arrow itself).
The boundary in degrees at least two is zero. In degree one the boundary
sends the arrow to `[1] - [0]` and the identity arrows to zero.
-/
namespace OMA.S_mo_321906

inductive Arrow where
  | id0 | step | id1
  deriving DecidableEq

open Arrow

def vertexMul {R : Type*} [CommRing R] (x y : Bool → R) : Bool → R :=
  fun v => x v * y v

/-- Category-algebra multiplication, using the convention `f * g = f ∘ g`. -/
def arrowMul {R : Type*} [CommRing R] (x y : Arrow → R) : Arrow → R
  | id0 => x id0 * y id0
  | step => x id1 * y step + x step * y id0
  | id1 => x id1 * y id1

def boundary {R : Type*} [CommRing R] (x : Arrow → R) : Bool → R
  | false => - x step
  | true => x step

/-- Even for the walking arrow, the prescribed products cannot be unified
as a differential graded algebra: no degree `(0,1)` multiplication can
satisfy the Leibniz rule with the prescribed degree-zero product. Nor do
the levelwise composition algebras form a complex with multiplicative
boundary maps. -/
theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R],
    (¬ ∃ mul01 : (Bool → R) →ₗ[R] (Arrow → R) →ₗ[R] (Arrow → R),
      ∀ x y, boundary (mul01 x y) = vertexMul x (boundary y)) ∧
    (¬ ∀ x y : Arrow → R,
      boundary (arrowMul x y) = vertexMul (boundary x) (boundary y)) := by
  sorry

end OMA.S_mo_321906
