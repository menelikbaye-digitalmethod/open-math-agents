import Mathlib

/-!
# Hölder continuity of Radon transform of smooth function

Source: https://mathoverflow.net/questions/421899
Credit: @pankajarm

What is stated:
We formalize a sufficient smoothness condition answering both parts of the question:
for any Schwartz function f ∈ 𝒮(ℝ^(n+1)), its Radon transform R[f](w, b) over unit
directions w ∈ S^n and offsets b ∈ ℝ satisfies (1) uniform L^∞ boundedness
(|R[f](w, b)| ≤ M) and (2) uniform (α, C)-Hölder continuity in b
(|R[f](w, b') - R[f](w, b)| ≤ C |b' - b|^α) for constants α, C > 0 independent of w.

Reading choices:
- In standard Radon transform theory, directions w are normalized to the unit sphere
  ‖w‖ = 1 (without normalization, δ(x^T (t w) - t b) = |t|^(-1) δ(x^T w - b) diverges
  as t → 0 for any nonnegative density f with positive integral over w^⊥).
- For any unit vector w ∈ ℝ^(n+1), the hyperplane integral ∫ δ(x^T w - b) f(x) dx is
  represented as ∫_{y ∈ ℝ^n} f(b • w + ι y) dy for any linear isometry ι : ℝ^n →ₗᵢ ℝ^(n+1)
  whose image is orthogonal to w; both bounds hold uniformly over all such (w, ι).
- Following the posted answer, we take the Schwartz space 𝒮(ℝ^(n+1)) as the sufficient
  smoothness class.

Asks left out:
- Necessary conditions or minimal fractional Sobolev regularity H^(α + 1/2) for a given
  Hölder exponent α ∈ (0, 1).

How it is settled:
Proved directly from Schwartz decay seminorms and the mean value theorem. Since
ι y ⊥ w and ‖w‖ = 1, Pythagoras gives ‖y‖ ≤ ‖s • w + ι y‖ for all s ∈ ℝ, so the
0th- and 1st-order Schwartz seminorms uniformly dominate both |f(b • w + ι y)| and
|f(b' • w + ι y) - f(b • w + ι y)| / |b' - b| by an integrable temperate-growth weight
on ℝ^n, yielding uniform boundedness and uniform Lipschitz (α = 1) continuity.
-/

namespace OMA.S_mo_421899

open MeasureTheory

/-- The Radon transform of f : ℝ^(n+1) → ℝ along the affine hyperplane {x | ⟪x, w⟫ = b},
    parametrized by a unit normal vector w and a linear isometry ι : ℝ^n →ₗᵢ ℝ^(n+1)
    orthogonal to w. -/
noncomputable def radonTransform {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (b : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), f (b • w + ι y)

theorem main :
    ∀ (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
      (∃ M : ℝ,
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b : ℝ, |radonTransform f w ι b| ≤ M) ∧
      (∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b b' : ℝ,
              |radonTransform f w ι b' - radonTransform f w ι b| ≤ C * |b' - b| ^ α) := by
  sorry

end OMA.S_mo_421899
