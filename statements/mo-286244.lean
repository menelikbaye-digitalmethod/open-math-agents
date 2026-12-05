import Mathlib

/-!
# An affine characterization of ellipsoids?

Source: https://mathoverflow.net/questions/286244
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `K` be a convex body of volume 1 in `ℝⁿ` and `x` a point of its boundary, and let `f_K(x)` be
the volume of the convex hull of the union of `K` with its reflection `2x − K` in `x`. For an
ellipsoid `f_K` is constant. The source asks four questions; `main` states the first one,
Question 1: if `f_K` is a constant function, must `K` be an ellipsoid? `main` states the
affirmative answer. The other questions (whether constant `f_K` forces `K` to be centrally
symmetric; the same as Question 1 for centrally symmetric `K`; and whether the ellipsoid value is
the maximum over `K` of the minimum of `f_K`) are not part of `main`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with its Lebesgue measure `volume`.
* A convex body is a compact convex set with nonempty interior; its boundary is `frontier K`.
* The reflection of `K` in `x` is the image of `K` under `y ↦ 2 • x - y`.
* `f_K` is a constant function: one value `c` with `f_K(x) = c` for every boundary point `x`.
* An ellipsoid is the image of the closed unit ball under an invertible affine map of `ℝⁿ`.
* Dimensions `n ≥ 1`, the range in which the source's value `e_n = 1 + 2σ_{n-1}/σ_n` is defined.
-/

namespace OMA.S_mo_286244

open MeasureTheory

/-- `f_K(x)`: the volume of the convex hull of `K` and its reflection in `x`. -/
noncomputable def f {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  volume (convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K))

/-- An ellipsoid: the image of the closed unit ball under an invertible affine map. -/
def IsEllipsoid {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    K = A '' Metric.closedBall 0 1

/-- Question 1: a convex body of volume 1 on whose boundary `f_K` is constant is an ellipsoid. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Convex ℝ K →
      (interior K).Nonempty → volume K = 1 →
      (∃ c, ∀ x ∈ frontier K, f K x = c) → IsEllipsoid K := by
  sorry

end OMA.S_mo_286244
