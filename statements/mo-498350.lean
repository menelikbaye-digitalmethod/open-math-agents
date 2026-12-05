import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Mean-median inequality for convex functions of a standard Gaussian

Source: https://mathoverflow.net/questions/498350 (Drew Brady, 2025).
Credit: @DanielSiwecki

The question asks for a proof that the mean of a convex function of a
standard n-dimensional Gaussian is at least its largest median. We use the
product of n independent real Gaussian measures with mean zero and variance
one. A median is a number with probability at least one half on each of its
two closed sides. IsGreatest selects the largest such number.

The expectation inequality is expressed by comparing the integrals of the
positive and negative parts of f - m. This is equivalent to E[f] >= m when
f is integrable, and also handles a possible infinite positive expectation
without using Lean's convention of assigning zero to nonintegrable Bochner
integrals. The source does not impose integrability.
-/

namespace OMA.S_mo_498350

open MeasureTheory ProbabilityTheory

noncomputable def standardGaussian (n : Nat) : Measure (Fin n -> Real) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def medianSet (n : Nat) (f : (Fin n -> Real) -> Real) : Set Real :=
  {m | (1 / 2 : ENNReal) <= standardGaussian n {x | f x <= m} /\
       (1 / 2 : ENNReal) <= standardGaussian n {x | m <= f x}}

theorem main : forall (n : Nat) (f : (Fin n -> Real) -> Real) (m : Real),
    ConvexOn Real Set.univ f -> IsGreatest (medianSet n f) m ->
    lintegral (standardGaussian n) (fun x => ENNReal.ofReal (m - f x)) <=
      lintegral (standardGaussian n) (fun x => ENNReal.ofReal (f x - m)) := by
  sorry

end OMA.S_mo_498350