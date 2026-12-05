import Mathlib

/-!
# Are Sobolev isometries in Minkowski space smooth?

Source: https://mathoverflow.net/questions/449019

Question: by Reshetnyak's theorem, if `Ω ⊆ ℝᵈ` is open and `f ∈ W^{1,∞}(Ω; ℝᵈ)` satisfies
`df ∈ SO(d)` almost everywhere, then `f` is smooth, hence an affine Euclidean isometry. Does the
same assertion hold in Minkowski space `ℝ^{1,d}`: if `f ∈ W^{1,∞}(Ω; ℝ^{1,d})` satisfies
`df ∈ SO(1,d)` almost everywhere, must `f` be smooth? `main` states the positive answer.

Conventions:
* Minkowski space `ℝ^{1,d}` is `Fin (d + 1) → ℝ` with the Lorentzian form
  `⟪v, w⟫ = -v₀ w₀ + v₁ w₁ + ⋯ + v_d w_d`; coordinate `0` is time.
* `SO(1,d)` is the group of linear maps of determinant `1` that preserve this form, the analogue
  of `SO(d)` in the Euclidean statement.
* Smoothness is a local property, so the regularity of the domain plays no role and `Ω` is any
  open set. A map is in `W^{1,∞}` near every point of `Ω` exactly when it is locally Lipschitz on
  `Ω`; such a map is differentiable almost everywhere (Rademacher) and its weak derivative is the
  pointwise derivative `fderiv ℝ f`. Where `f` is not differentiable, `fderiv ℝ f` is `0`, which
  is not in `SO(1,d)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_449019

open scoped ContDiff
open MeasureTheory

/-- The Lorentzian form `-v₀ w₀ + ∑ᵢ vᵢ₊₁ wᵢ₊₁` on `ℝ^{1,d} = Fin (d + 1) → ℝ`. -/
def minkowski {d : ℕ} (v w : Fin (d + 1) → ℝ) : ℝ :=
  -(v 0 * w 0) + ∑ i : Fin d, v i.succ * w i.succ

/-- `L ∈ SO(1,d)`: `L` preserves the Lorentzian form and has determinant `1`. -/
def IsProperLorentz {d : ℕ} (L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) : Prop :=
  (∀ v w, minkowski (L v) (L w) = minkowski v w) ∧
    LinearMap.det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) = 1

theorem main :
    ∀ (d : ℕ) (Ω : Set (Fin (d + 1) → ℝ)) (f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ),
      IsOpen Ω → LocallyLipschitzOn Ω f →
        (∀ᵐ x, x ∈ Ω → IsProperLorentz (fderiv ℝ f x)) →
          ContDiffOn ℝ ∞ f Ω := by
  sorry

end OMA.S_mo_449019
