import Mathlib

/-!
# Curvature of curves through a point of a surface smoothly embedded in Euclidean space
[Source](https://mathoverflow.net/questions/441336)
-/

namespace OMA.S_mo_441336

/-- Curvature of a regular curve `γ : ℝ → E` at parameter `t`, using the real Euclidean inner
product `RCLike.re (inner 𝕜 · ·)` (which agrees with the standard Euclidean inner product on
both `ℝ^n` and `ℂ^m = ℝ^{2m}`). -/
noncomputable def curveCurvature {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t : ℝ) : ℝ :=
  let v := deriv γ t
  let a := iteratedDeriv 2 γ t
  ‖a - ((RCLike.re (inner 𝕜 a v) / ‖v‖ ^ 2 : ℝ) : 𝕜) • v‖ / ‖v‖ ^ 2

/-- Unit tangent vector at angle `θ` in `ℝ²`. -/
noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Normal section curve `C(θ)` at angle `θ` for a surface in `ℝ^{2+d}` given locally as the
graph of `f : ℝ² → ℝ^d` over its tangent plane `ℝ² × {0}` at the origin. -/
noncomputable def realNormalSection {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) (θ : ℝ) (t : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (t • unitDir θ, f (t • unitDir θ))

/-- Normal section curve `C(θ)` at angle `θ` for a Riemann surface holomorphically embedded in
`ℂ^{1+d} = ℝ^{2(1+d)}` given locally as the graph of a holomorphic map `f : ℂ → ℂ^d` over its
complex tangent line `ℂ × {0}` at the origin. -/
noncomputable def holoNormalSection {d : ℕ}
    (f : ℂ → EuclideanSpace ℂ (Fin d)) (θ : ℝ) (t : ℝ) :
    WithLp 2 (ℂ × EuclideanSpace ℂ (Fin d)) :=
  WithLp.toLp 2
    ((t : ℂ) * Complex.exp (θ * Complex.I), f ((t : ℂ) * Complex.exp (θ * Complex.I)))

theorem main :
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)),
      ContDiffAt ℝ 2 f 0 → f 0 = 0 → fderiv ℝ f 0 = 0 →
      ∃ (H u w : EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ),
        inner ℝ u w = 0 ∧
        ∀ θ : ℝ,
          curveCurvature (𝕜 := ℝ) (realNormalSection f θ) 0 =
            ‖H + Real.cos (2 * (θ - θ₀)) • u + Real.sin (2 * (θ - θ₀)) • w‖) ∧
    (∀ (d : ℕ) (f : ℂ → EuclideanSpace ℂ (Fin d)),
      ContDiffAt ℂ 2 f 0 → f 0 = 0 → deriv f 0 = 0 →
      ∀ θ : ℝ,
        curveCurvature (𝕜 := ℂ) (holoNormalSection f θ) 0 = ‖iteratedDeriv 2 f 0‖) := by
  sorry

end OMA.S_mo_441336
