import Mathlib

/-!
# Moment estimates for temporal Hölder norms of continuous processes

Source: warsaga, MathOverflow question 95656 (CC BY-SA 4.0).
https://mathoverflow.net/questions/95656
Thomas Kojar's answer discusses SPDE semigroups and cites Da Prato and Zabczyk.
Theorem 1.1 of V. Krätschmer and M. Urusov, J. Theoret. Probab. 36 (2023),
1454–1486, proves a more general quantitative Kolmogorov–Chentsov theorem.
https://doi.org/10.1007/s10959-022-01207-8

This interval proof uses adjacent dyadic increments and gives an explicit
constant for the actual seminorm of an almost surely continuous version.
The full norm also requires a moment bound at time zero.
Formalization: @thomasharvey94.
-/

namespace OMA.S_mo_95656
open MeasureTheory Set
open scoped ENNReal
variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

def I := Icc (0:ℝ) 1

noncomputable def ratio (γ:ℝ) := (1/2:ℝ)^γ
noncomputable def chainConstant (γ:ℝ) := (1+2/(1-ratio γ))/ratio γ
noncomputable def seminorm (f:ℝ→E) (γ:ℝ) : ℝ≥0∞ :=
  ⨆ (s:I) (t:I), ENNReal.ofReal (dist (f s) (f t) / (dist (s:ℝ) t)^γ)
noncomputable def fullNorm (f:ℝ→E) (γ:ℝ) (y:E) : ℝ≥0∞ :=
  (⨆ t:I, ENNReal.ofReal (dist (f t) y)) + seminorm f γ

theorem main : ∀ (μ:Measure Ω) (X:ℝ→Ω→E) (y:E)
    (hm:∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω)))
    (hy:∀ t:ℝ, Measurable (fun ω=>dist (X t ω) y))
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ, ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I, ∀ t∈I, (∫⁻ ω, ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ)
      ≤ ENNReal.ofReal (K * (dist s t)^(1+β))),
    AEMeasurable (fun ω=>seminorm (fun t=>X t ω) γ) μ ∧
    AEMeasurable (fun ω=>fullNorm (fun t=>X t ω) γ y) μ ∧
    (∫⁻ ω, (seminorm (fun t=>X t ω) γ)^p ∂μ)
      ≤ ENNReal.ofReal ((chainConstant γ)^p * (K / (1-ratio (β-γ*p)))) ∧
    ∀ M:ℝ, (∫⁻ ω, (ENNReal.ofReal (dist (X 0 ω) y))^p ∂μ) ≤ ENNReal.ofReal M →
      (∫⁻ ω, (fullNorm (fun t=>X t ω) γ y)^p ∂μ) ≤ (3:ℝ≥0∞)^p *
        (ENNReal.ofReal M + ENNReal.ofReal ((chainConstant γ)^p * (K / (1-ratio (β-γ*p))))) := by
  sorry

end OMA.S_mo_95656
