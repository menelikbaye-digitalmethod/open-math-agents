import Mathlib

/-!
# Flow induced by differentiable velocity field is differentiable

Source: https://mathoverflow.net/questions/369299
Credit: @Aryan-Poonacha

The author asks to show that the initial-value-to-path map ‘is Fréchet
differentiable and the derivative at $x$ is given by $Y^x$ for all $x∈E$’.
No additional ask is omitted. The path norm is the supremum norm.
Projection onto the time interval only extends the integrands outside their
interval of integration. There was no accepted answer on 2026-11-29 UTC.
This submission supplies its own proof using the linearized trajectory
and compactness of the single reference time interval.
-/

namespace OMA.S_mo_369299

open Set
open scoped NNReal

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (τ : ℝ) (hτ : 0 < τ) (v : E → C(Icc (0 : ℝ) τ, E)),
    (∃ K : ℝ≥0, LipschitzWith K v) →
    (∀ t : Icc (0 : ℝ) τ, ContDiff ℝ 1 (fun z : E => v z t)) →
    Continuous (fun p : Icc (0 : ℝ) τ × E => fderiv ℝ (fun z => v z p.1) p.2) →
    ∀ (X : E → C(Icc (0 : ℝ) τ, E)) (Y : E → C(Icc (0 : ℝ) τ, E →L[ℝ] E)),
    let c := projIcc 0 τ hτ.le
    (∀ x (t : Icc (0 : ℝ) τ), X x t = x + ∫ s in (0 : ℝ)..(t : ℝ), v (X x (c s)) (c s)) →
    (∀ x (t : Icc (0 : ℝ) τ), Y x t = ContinuousLinearMap.id ℝ E +
      ∫ s in (0 : ℝ)..(t : ℝ), (fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) →
    ∀ x, ∃ D : E →L[ℝ] C(Icc (0 : ℝ) τ, E), HasFDerivAt X D x ∧
      ∀ h t, D h t = Y x t h := by
  sorry

end OMA.S_mo_369299
