import Mathlib
/-! # Convolution of Wiener measure and measure on Cameron–Martin space
https://mathoverflow.net/questions/385900

Counterexample on [0,2]. Only the indicated two-increment marginal of Wiener measure is needed; the result applies to any path measure with this marginal. The rate after time one is -B₁/2. Its integrated path is `drift B₁`; the step stochastic exponential at time two is `density (inc p)`. Unit terminal expectation ensures the positive local martingale is a martingale.
-/
namespace OMA.S_mo_385900
open MeasureTheory ProbabilityTheory
abbrev I := Set.Icc (0:ℝ) 2
abbrev P := C(I,ℝ)
instance : MeasurableSpace P := borel P
instance : BorelSpace P := ⟨rfl⟩
def t1 : I := ⟨1,by norm_num⟩
def t2 : I := ⟨2,by norm_num⟩
noncomputable def inc (p : P) := (p t1,p t2-p t1)
noncomputable def drift (x : ℝ) : P := ⟨fun t => -(x/2)*max ((t:ℝ)-1) 0, by fun_prop⟩
noncomputable def N := gaussianReal 0 1
noncomputable def W := N.prod N
noncomputable def density (p : ℝ × ℝ) := ENNReal.ofReal (Real.exp ((-p.1/2)*p.2 - (p.1/2)^2/2))
theorem main : ∀ (μ : Measure P) [IsProbabilityMeasure μ], μ.map inc = W →
  (∫⁻ p, density (inc p) ∂μ) = 1 ∧
  ((μ.prod (N.map drift)).map (fun p => p.1 + p.2)) ≠ μ.withDensity (fun p => density (inc p)) := by sorry
end OMA.S_mo_385900
