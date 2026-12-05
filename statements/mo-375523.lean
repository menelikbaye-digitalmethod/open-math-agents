import Mathlib

open scoped InnerProductSpace

/-!
# Orbit of the round conformal structure on the sphere under SL(3, ℝ)

Source: https://mathoverflow.net/questions/375523
Credit: @harryxo

What is the SL(3, ℝ)-orbit of the standard conformal structure on the 2-sphere at infinity?
The answer identifies this orbit with SL(3, ℝ) modulo SO(3, ℝ).

Formalization notes:
* The sphere at infinity consists of positive rays in Euclidean three-space. At a ray
  represented by a nonzero vector `x`, tangent vectors can be represented by vectors
  `u, v` modulo the radial direction. The form `directionForm T x u v` is the inner
  product of the projections of `T u` and `T v` orthogonal to `T x`. The differential
  of the map to the unit direction has the additional factor `1 / ‖T x‖ ^ 2` in the
  metric, which is positive and hence has no effect on the conformal class.
* An element `A` acts on the round conformal structure by pullback along `A.symm`.
  Equality of the two orbit points of `A` and `B` means the resulting tangent forms
  are positively proportional at each ray.
* For determinant-one maps, `A⁻¹ B` is in SO(3, ℝ) exactly when it preserves the
  Euclidean inner product. Thus `main` identifies the fibers of the orbit map with the
  left cosets of SO(3, ℝ), describing the orbit as SL(3, ℝ) / SO(3, ℝ).
-/

namespace OMA.S_mo_375523

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The projected inner product representing the pullback conformal class at a ray. -/
noncomputable def directionForm (T : E ≃ₗ[ℝ] E) (x u v : E) : ℝ :=
  ⟪T u, T v⟫_ℝ - ⟪T x, T u⟫_ℝ * ⟪T x, T v⟫_ℝ / ⟪T x, T x⟫_ℝ

theorem main : ∀ A B : E ≃ₗ[ℝ] E, A.det = 1 → B.det = 1 →
    ((∀ x : E, x ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∀ u v : E,
      directionForm A.symm x u v = c * directionForm B.symm x u v) ↔
    (∀ u v : E, ⟪A.symm (B u), A.symm (B v)⟫_ℝ = ⟪u, v⟫_ℝ)) := by
  sorry

end OMA.S_mo_375523
