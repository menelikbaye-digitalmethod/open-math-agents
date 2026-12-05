import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
A classical one-dimensional diffusion, observed at two times a fixed positive
lag apart. Its marginal density solves the forward Kolmogorov equation and
its transition density solves the ordinary backward and forward equations in
the first and second time arguments. The theorem obtains two PDEs for the
joint density along the diagonal time shift. The first uses a forward drift
conditioned on a future endpoint. The second uses the reverse-time drift and
the ordinary one-time marginal.

Question: https://mathoverflow.net/questions/455109
Reverse-time drift: Haussmann and Pardoux, Ann. Probab. 14 (1986), 1188–1205.
Diffusion bridges: Delyon and Hu, Stochastic Process. Appl. 116 (2006), 1660–1675.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace OMA.S_mo_455109
noncomputable section

abbrev Field := ℝ → ℝ → ℝ
abbrev Transition := ℝ × ℝ → ℝ → ℝ → ℝ

/-- The forward Kolmogorov operator, with variance coefficient v. -/
def forward (b v f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun z => b z*f z) x + deriv (deriv (fun z => v z*f z)) x/2

def generator (b v f : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x*deriv f x + v x*deriv (deriv f) x/2

def variance (a : Field) (t x : ℝ) : ℝ := a t x ^ 2

/-- Smooth classical marginal and transition densities. The two time variables
of p are respectively the starting and ending time. -/
structure ClassicalData (b a r : Field) (p : Transition) : Prop where
  drift_smooth : ∀ t > 0, ContDiff ℝ 2 (b t)
  variance_smooth : ∀ t > 0, ContDiff ℝ 2 (variance a t)
  marginal_smooth : ∀ t > 0, ContDiff ℝ 2 (r t)
  kernel_smooth : ∀ t > 0, ∀ u > t, ∀ y, ContDiff ℝ 2 (fun x => p (t,u) x y)
  time_regular : ∀ t > 0, ∀ u > t, ∀ x y, DifferentiableAt ℝ (fun z => p z x y) (t,u)
  marginal_forward : ∀ t > 0, ∀ x, HasDerivAt (fun s => r s x) (forward (b t) (variance a t) (r t) x) t
  kernel_backward : ∀ t > 0, ∀ u > t, ∀ x y,
    deriv (fun s => p (s,u) x y) t = - generator (b t) (variance a t) (fun z => p (t,u) z y) x
  kernel_forward : ∀ t > 0, ∀ u > t, ∀ x y,
    deriv (fun s => p (t,s) x y) u = forward (b u) (variance a u) (fun z => p (t,u) x z) y

/-- Joint density at the two times, the second being δ after the first. -/
def lagDensity (r : Field) (p : Transition) (δ t x y : ℝ) : ℝ :=
  r t x * p (t,t+δ) x y

def bridgeDrift (b a : Field) (p : Transition) (δ t y x : ℝ) : ℝ :=
  b t x + variance a t x * deriv (fun z => p (t,t+δ) z y) x / p (t,t+δ) x y

def reverseDrift (b a r : Field) (t x : ℝ) : ℝ :=
  -b t x + deriv (fun z => variance a t z*r t z) x / r t x


/-- The actual joint law and its two evolution equations, at every positive
time and positive lag for which the classical densities are strictly positive. -/
theorem main : ∀ (b a r : Field) (p : Transition) (h : ClassicalData b a r p)
    (δ t : ℝ) (hδ : 0<δ) (ht : 0<t) (hr : ∀ z, 0 < r t z)
    (hp : ∀ x y, 0 < p (t,t+δ) x y) (hmk : Measurable (Function.uncurry (p (t,t+δ))))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (hm : μ = volume.withDensity (fun x => ENNReal.ofReal (r t x)))
    (hK : ∀ x, K x = volume.withDensity (fun y => ENNReal.ofReal (p (t,t+δ) x y))),
    μ ⊗ₘ K = volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (lagDensity r p δ t z.1 z.2)) ∧
    ∀ x y : ℝ,
      HasDerivAt (fun s => lagDensity r p δ s x y)
        (forward (bridgeDrift b a p δ t y) (variance a t) (fun z => lagDensity r p δ t z y) x +
          forward (b (t+δ)) (variance a (t+δ)) (lagDensity r p δ t x) y) t ∧
      HasDerivAt (fun s => lagDensity r p δ s x y)
        (-forward (reverseDrift b a r t) (variance a t) (fun z => lagDensity r p δ t z y) x +
          forward (b (t+δ)) (variance a (t+δ)) (lagDensity r p δ t x) y) t := by
  sorry

end
end OMA.S_mo_455109
