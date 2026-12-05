import Mathlib

/-!
# How large are the smallest-area projections of a high-dimensional convex body?

Source: https://mathoverflow.net/questions/155728
Credit: @ssepic

Let `B` be a convex body in `ℝ^d` (standard Euclidean structure) in isotropic position:
`∫_B x dx = 0` and `(1/|B|_d) ∫_B x_i x_j dx = δ_ij`. Then
`inf_{‖ξ‖ = 1} |pr_{ξ^⊥} B|_{d-1} / |B|_d ≤ c_d` for a constant `c_d` depending only on `d`.
Question: is it true that `lim_{d → ∞} c_d < ∞`?

Conventions:
* `c_d` is the best such constant, `c_d = sup_B inf_ξ |pr_{ξ^⊥} B|_{d-1} / |B|_d` over the
  isotropic convex bodies `B ⊆ ℝ^d`; it is finite for each `d`, so "`lim c_d < ∞`" is read as
  "`c_d` stays bounded as `d → ∞`": there is one `C` such that every isotropic convex body in
  every dimension has a hyperplane projection of `(d-1)`-volume at most `C |B|_d`. We state it
  for `d ≥ 2` (finitely many small `d` do not affect boundedness).
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`; a convex body is a compact convex set with nonempty
  interior; `|·|_d` is Lebesgue measure `volume`.
* `pr_{ξ^⊥}` is the orthogonal projection onto the hyperplane `K = (ℝ ∙ ξ)ᗮ`, and
  `|·|_{d-1}` is the Lebesgue measure `volume` of the `(d-1)`-dimensional inner product space
  `K` (the Haar measure giving an orthonormal parallelepiped volume `1`), applied to the
  image `pr_{ξ^⊥} B ⊆ K`.
-/

namespace OMA.S_mo_155728

open MeasureTheory

/-- `B ⊆ ℝ^d` is a convex body in isotropic position: barycenter `0` and normalized second
moments `(1/|B|) ∫_B x_i x_j = δ_ij`. -/
def IsIsotropicConvexBody {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧ (interior B).Nonempty ∧
    (∫ x in B, x) = 0 ∧
    ∀ i j : Fin d, (volume B).toReal⁻¹ * ∫ x in B, x i * x j = if i = j then 1 else 0

/-- The `c_d` stay bounded: one constant `C` such that every isotropic convex body `B` in
every dimension `d ≥ 2` has a unit vector `ξ` with `|pr_{ξ^⊥} B|_{d-1} ≤ C |B|_d`. -/
theorem main :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ B : Set (EuclideanSpace ℝ (Fin d)), IsIsotropicConvexBody B →
      ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧
        (volume ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto '' B)).toReal ≤ C * (volume B).toReal := by
  sorry

end OMA.S_mo_155728
