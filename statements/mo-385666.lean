import Mathlib

universe u

namespace OMA.S_mo_385666

open Set

/-- The length of a curve `γ : [0,1] → X`: its total variation on `[0,1]`
(for a piecewise smooth curve in a Riemannian manifold this is its Riemannian length). -/
noncomputable def curveLength {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) : ENNReal :=
  eVariationOn γ (Icc (0 : ℝ) 1)

/-- The intrinsic distance `d_Ω(y, y')` of a set `Ω`: the infimum of the lengths of the
continuous curves `γ : [0,1] → Ω` from `y` to `y'` (it is `⊤` when there is no such curve). -/
noncomputable def intrinsicDist {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (y y' : X) :
    ENNReal :=
  ⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc (0 : ℝ) 1)) (_ : γ 0 = y) (_ : γ 1 = y')
    (_ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω), curveLength γ

/-- `X` is a length space: the distance of two points is the infimum of the lengths of the
curves joining them. The Riemannian distance `ρ` of a connected Riemannian manifold `M`
has this property. -/
def IsLengthSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ a b : X, intrinsicDist univ a b = edist a b

/-- MathOverflow 385666. Theorem 6.1 of Saloff-Coste (J. Differential Geom. 36, 1992) gives,
for `0 < δ < 1`, `B(x, r) ⊆ Ω`, `y, y' ∈ B(x, δ r)` and `t' < t < t' + r²`, the lower bound
`p_Ω(y,t,y',t') ≥ e^{-C₁(1+Kτ)} V(y,√t)^{-1/2} V(y',√t)^{-1/2} exp(-C₂ ρ(y,y')² / t)`
with the distance `ρ` of `M` rather than the intrinsic distance `d_Ω` of `Ω`. The asker asks
how a Gaussian in `ρ` can be right when `d_Ω` may be much larger than `ρ`.

Answer: on the region where the bound is claimed the two distances are comparable, with
constants depending only on `δ`: `ρ ≤ d_Ω ≤ ρ / (1 - δ)` for `y, y' ∈ B(x, δ r)`. Hence the
Gaussian factor `exp(-C d_Ω² / t)` (the one a Harnack chain inside `B(x, r)` produces)
dominates `exp(-(C / (1 - δ)²) ρ² / t)`, so the bound in `ρ` holds with `C₂` depending on `δ`
(and conversely, since `ρ ≤ d_Ω`). In the asker's arc example the two points near the
ends of `Ω` do not lie in `B(x, δ r)`, so they are not covered by the theorem. Here `M` is any
length space (the Riemannian distance is a length metric). -/
theorem main :
    ∀ {X : Type u} [PseudoMetricSpace X], IsLengthSpace X →
    ∀ (Ω : Set X) (x : X) (r δ : ℝ), 0 < δ → δ < 1 → Metric.ball x r ⊆ Ω →
    ∀ (y y' : X), y ∈ Metric.ball x (δ * r) → y' ∈ Metric.ball x (δ * r) →
    edist y y' ≤ intrinsicDist Ω y y' ∧
    intrinsicDist Ω y y' ≤ ENNReal.ofReal (1 / (1 - δ)) * edist y y' ∧
    ∀ C t : ℝ, 0 ≤ C → 0 < t →
      Real.exp (-(C / (1 - δ) ^ 2) * dist y y' ^ 2 / t) ≤
        Real.exp (-C * (intrinsicDist Ω y y').toReal ^ 2 / t) := by
  sorry

end OMA.S_mo_385666
