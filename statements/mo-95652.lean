import Mathlib

namespace OMA.S_mo_95652

/-- The curve given by y² + y = x³ over the algebraic closure of the two-element field. -/
noncomputable abbrev curve : WeierstrassCurve.Affine (AlgebraicClosure (ZMod 2)) :=
  ⟨0, 0, 1, 0, 0⟩

/-- This affine coordinate ring is a Dedekind domain with infinite ideal class group. -/
theorem main : IsDedekindDomain curve.CoordinateRing ∧ Infinite (ClassGroup curve.CoordinateRing) := by
  sorry

end OMA.S_mo_95652
