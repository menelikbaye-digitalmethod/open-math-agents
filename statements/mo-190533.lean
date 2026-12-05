import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Total variation convergence for the Ornstein–Uhlenbeck process

MathOverflow question https://mathoverflow.net/questions/190533/speed-of-approach-to-invariant-measure

For dX_t = -X_t dt + dW_t, write r = exp(-t). The integrating-factor solution
started from x has the normal law of mean r*x and variance v = (1-r^2)/2.
The independent Gaussian increment representation preserves the normal law
of mean zero and variance w = 1/2. The code checks this semigroup and the
invariance identity using the standard affine transformations and
convolution of the real Gaussian laws.

Write TV for the supremum of absolute discrepancies over measurable events.
For two densities p,q let A = integral sqrt(p*q). Cauchy–Schwarz applied to
abs(sqrt(p)-sqrt(q)) * (sqrt(p)+sqrt(q)) gives TV ≤ sqrt(1-A^2).
For the normal laws with means m,n and positive variances v,w,
completing the square gives

    A^2 = 2*sqrt(v*w)/(v+w) * exp(-(m-n)^2/(2*(v+w))).

For the above OU parameters this implies, for every t>0,

    TV(law(X_t), invariant law) ≤ exp(-t)*(abs(x)+exp(-t)).

Indeed, put s=v+w, c=2*sqrt(v*w)/s and k=(r*x)^2/(2*s). Then
1-A^2=(sqrt(v)-sqrt(w))^2/s+c*(1-exp(-k)). Since s≥1/2, the first term is
at most r^4 and the second at most r^2*x^2. In particular x=1 gives
exp(-t)+exp(-2*t), and x=0 gives exp(-2*t). For the use of Hellinger
affinity in OU total variation, see Barrera (2018), Appendix A,
https://doi.org/10.1214/16-BJPS337.

Convergence is pointwise in the starting state. At any finite fixed time
the supremum of TV over all x is exactly one. For large positive R select
x so that r*x=2R and use the event (R,infinity). Its probability under the
transition law tends to one while its invariant probability tends to zero.
Consequently a uniform operator-norm bound for the centered transition
semigroup on all bounded measurable functions cannot decay. The uncentered
semigroup also fixes constant functions.

Finally, uniqueness of an invariant measure alone does not give TV
convergence, even with locally Lipschitz coefficients. The diffusion
coefficient can be identically zero and the drift equal to -x, in which
case X_t=exp(-t)*x. A probability invariant for the time-one map must give
full mass to zero, because the bounded function exp(-abs(x)) strictly
increases at every x≠0 under this map. From x≠0 the time-t law assigns no
mass to {0} for every finite t, giving TV exactly one. This counterexample
and its invariant-measure uniqueness are checked on the actual measures.
-/

namespace OMA.S_mo_190533

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

def eventTV (μ ν : Measure ℝ) : ℝ :=
  ⨆ s : {A : Set ℝ // MeasurableSet A}, |μ.real s.1 - ν.real s.1|

def contraction (t x : ℝ) : ℝ := Real.exp (-t) * x

def affinity (p q : ℝ → ℝ) : ℝ := ∫ x, Real.sqrt (p x) * Real.sqrt (q x)

def gaussianAffinitySquared (m n : ℝ) (v w : ℝ≥0) : ℝ :=
  (2 * Real.sqrt ((v : ℝ) * (w : ℝ)) / ((v : ℝ) + (w : ℝ))) *
    Real.exp (-(m - n) ^ 2 / (2 * ((v : ℝ) + (w : ℝ))))

def ouVariance (t : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 - Real.exp (-t) ^ 2) / 2)

def ouLaw (x t : ℝ) : Measure ℝ :=
  gaussianReal (contraction t x) (ouVariance t)

def ouInvariant : Measure ℝ := gaussianReal 0 (1 / 2)

def ouStep (t : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.map (contraction t)) ∗ gaussianReal 0 (ouVariance t)

theorem main :
    (∀ x : ℝ, ouLaw x 0 = Measure.dirac x) ∧
    (∀ s t x : ℝ, 0 ≤ s → 0 ≤ t → ouStep t (ouLaw x s) = ouLaw x (s + t)) ∧
    (∀ t : ℝ, 0 ≤ t → ouStep t ouInvariant = ouInvariant) ∧
    (∀ (m n : ℝ) (v w : ℝ≥0), v ≠ 0 → w ≠ 0 →
      affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2 = gaussianAffinitySquared m n v w ∧
      eventTV (gaussianReal m v) (gaussianReal n w) ≤ Real.sqrt (1 - gaussianAffinitySquared m n v w)) ∧
    (∀ x t : ℝ, 0 < t →
      eventTV (ouLaw x t) ouInvariant ≤ Real.exp (-t) * (|x| + Real.exp (-t))) ∧
    (∀ x : ℝ, Tendsto (fun t : ℝ => eventTV (ouLaw x t) ouInvariant) atTop (𝓝 0)) ∧
    (∀ t : ℝ, 0 ≤ t → (⨆ x : ℝ, eventTV (ouLaw x t) ouInvariant) = 1) ∧
    (∀ t x : ℝ, HasDerivAt (fun s => contraction s x) (-contraction t x) t) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ.map (contraction 1) = μ ↔ μ = Measure.dirac 0) ∧
    (∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      eventTV ((Measure.dirac x).map (contraction t)) (Measure.dirac 0) = 1) := by
  sorry

end

end OMA.S_mo_190533
