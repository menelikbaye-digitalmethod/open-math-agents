import Mathlib

/-!
# Minimum solid angle and aspect ratio of an $n$-simplex

Source: https://mathoverflow.net/questions/89807
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

For a nondegenerate `d`-simplex `T ⊆ ℝ^d` the source considers the minimum solid angle
`σ_min(T)` at its vertices and the aspect ratio `ρ(T) = r/R`, the quotient of the radii of the
insphere and the circumsphere. It asks for a relation between the two in arbitrary dimension
that would generalize Theorem 6.1 of A. Liu and B. Joe (BIT 34, 1994) for tetrahedra,
`(√3/24) ρ² ≤ σ_min ≤ (2/3^{1/4}) √ρ`. In its comments the source stresses the direction that a
simplex with a small solid angle at a vertex must be degenerate, which is a lower bound for
`σ_min` in terms of `ρ`.

`main` states the two-sided relation in every dimension `d ≥ 2`, with the exponents of Liu and Joe's
bounds (`ρ²` and `√ρ` for `d = 3`): there are constants `c_d, C_d > 0`, depending only on `d`, such that
`c_d · ρ(T)^(d-1) ≤ σ_min(T) ≤ C_d · √ρ(T)` for every `d`-simplex `T ⊆ ℝ^d`. Not stated: the best
constants.

Conventions.
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. A `d`-simplex is given by `d + 1` affinely independent
  vertices `v`, and `T` is their convex hull.
* The solid angle at the vertex `vᵢ` is the surface measure of the set of unit directions `u` with
  `vᵢ + t u ∈ T` for some `t > 0`. The surface measure is Mathlib's `Measure.toSphere` of `volume`,
  the `(d-1)`-dimensional area of the unit sphere (steradians for `d = 3`, total `4π`; Mathlib's
  `Measure.toSphere_apply'` gives `σ(A) = d · vol {t a | a ∈ A, 0 < t < 1}` for measurable `A`).
  `σ_min(T)` is the minimum over the `d + 1` vertices.
* The inradius `r(T)` is the largest radius of a closed ball contained in `T` (the radius of the
  insphere), written as a supremum. The circumradius `R(T)` is Mathlib's
  `Affine.Simplex.circumradius`.
-/

namespace OMA.S_mo_89807

open MeasureTheory

/-- The solid angle of the simplex with vertices `v` at the vertex `v i`. -/
noncomputable def solidAngle {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∃ t : ℝ, 0 < t ∧ v i + t • (u : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v)}).toReal

/-- The minimum solid angle over the vertices. -/
noncomputable def minSolidAngle {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ i, solidAngle v i

/-- The inradius: the largest radius of a closed ball contained in the simplex. -/
noncomputable def inradius {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {s : ℝ | ∃ c : EuclideanSpace ℝ (Fin d),
    Metric.closedBall c s ⊆ convexHull ℝ (Set.range v)}

/-- In every dimension `d ≥ 2` there are `c_d, C_d > 0` with
`c_d · (r/R)^(d-1) ≤ σ_min ≤ C_d · √(r/R)` for every `d`-simplex in `ℝ^d`. -/
theorem main : ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      c * (inradius v /
          (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ^ (d - 1) ≤
        minSolidAngle v ∧
      minSolidAngle v ≤ C * Real.sqrt (inradius v /
          (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) := by
  sorry

end OMA.S_mo_89807
