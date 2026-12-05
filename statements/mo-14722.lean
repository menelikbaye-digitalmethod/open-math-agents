import Mathlib

/-!
# Integrable solutions to an elliptic PDE on divergence form have a definite sign

Source: https://mathoverflow.net/questions/14722
Credit: @natejohn86nh

The source (Harald Hanche-Olsen) states: let `f : ℝⁿ → ℝⁿ` be a smooth, bounded vector field and
let `u : ℝⁿ → ℝ` satisfy `-Δu = div(f u)`. If `u ∈ L¹(ℝⁿ)`, then `u` has one sign: either `u > 0`
everywhere, or `u < 0` everywhere, or `u = 0` everywhere. The asker proves this for `n = 1` and,
via parabolic equations, for `n > 1`, and asks for a direct elliptic proof. A proof method cannot
be stated in Lean, so `main` states the claim itself.

Modelling choices:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with `n ≥ 1`, with Lebesgue measure (`volume`), so
  `u ∈ L¹` is `MeasureTheory.Integrable u`.
* Smooth is `ContDiff ℝ (⊤ : ℕ∞)` (C^∞); bounded is a uniform bound on `‖f x‖`.
* The source does not state the regularity of `u`; we read the equation classically and assume
  `u` is `C²`. (By elliptic regularity a `C²` solution with smooth `f` is smooth, so assuming
  `u` smooth instead would give an equivalent statement.)
* `Δ` is Mathlib's Laplacian (`Laplacian.laplacian`, the trace of the second derivative).
  Mathlib has no divergence of a vector field on `ℝⁿ`, so `divergence` below is the usual
  `div g = ∑ᵢ ∂gᵢ/∂xᵢ` in the standard coordinates.
-/

namespace OMA.S_mo_14722

/-- The divergence `div g (x) = ∑ᵢ ∂ gᵢ / ∂ xᵢ (x)` of a vector field `g` on `ℝⁿ`,
in the standard coordinates. -/
noncomputable def divergence {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ g x (EuclideanSpace.single i 1) i

/-- If `f` is a smooth bounded vector field on `ℝⁿ` and `u ∈ L¹(ℝⁿ)` solves
`-Δu = div(f u)`, then `u > 0` everywhere, or `u < 0` everywhere, or `u = 0` everywhere. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (u : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f →
        (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        ContDiff ℝ 2 u →
        (∀ x, -(Laplacian.laplacian u x) = divergence (fun y => u y • f y) x) →
        MeasureTheory.Integrable u →
        (∀ x, 0 < u x) ∨ (∀ x, u x < 0) ∨ (∀ x, u x = 0) := by
  sorry

end OMA.S_mo_14722
