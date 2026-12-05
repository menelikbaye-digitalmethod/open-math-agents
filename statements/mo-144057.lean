import Mathlib

/-! # The associated graded of a mixed Hodge module
Source: https://mathoverflow.net/questions/144057

The fullness obstruction on a point, for the simple rational Hodge object ℚ(0).
Its rational space is ℚ, its complexification is ℂ, and only degree zero of
its Hodge associated graded is nonzero. Thus on both sides endomorphisms
are unrestricted linear endomorphisms over the indicated fields; the
one-degree grading also makes every target endomorphism equivariant.
The map displayed below is scalar extension in these identifications.
-/
namespace OMA.S_mo_144057

theorem main : ¬ Function.Surjective
    (fun f : ℚ →ₗ[ℚ] ℚ => (f 1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by sorry

end OMA.S_mo_144057
