import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_18633

universe u

/-- Pairwise intersections of affine open subschemes are affine. -/
def HasAffineIntersections (X : Scheme.{u}) : Prop :=
  ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V)

/-- The affine-intersection property holds for separated schemes. More
generally, the exact condition is affineness of the diagonal. -/
theorem main : ∀ X : Scheme.{u},
    (X.IsSeparated → HasAffineIntersections X) ∧
    (HasAffineIntersections X ↔ IsAffineHom (pullback.diagonal (terminal.from X))) := by
  sorry

end OMA.S_mo_18633
