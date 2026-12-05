import Mathlib

/-! Source: https://mathoverflow.net/questions/390751 -/

namespace OMA.S_mo_390751

/-- The stabilizer of a nonempty affine plane in the Euclidean group is
exactly the fixed subgroup of conjugation by reflection in the plane.
This gives the symmetric homogeneous space structure on the affine
Grassmannian, for every plane dimension. -/
theorem main :
    ∀ (n : ℕ) (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
      [Nonempty s],
    ∃ σ : (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) ≃*
        (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)),
      Function.Involutive σ ∧ ∀ g,
        σ g = g ↔ s.map g.toAffineEquiv.toAffineMap = s := by sorry

end OMA.S_mo_390751
