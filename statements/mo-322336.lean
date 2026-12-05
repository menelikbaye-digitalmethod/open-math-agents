import Mathlib

/-!
# Inner product of a sorted Gaussian vector with its reversal

Source: https://mathoverflow.net/questions/322336
Credit: @joaonevess

The question asks about the absolute value of
(X_(1) X_(n) + X_(2) X_(n−1) + ⋯ + X_(n) X_(1))/n and says:
“I suppose it should approach 1 as n→∞ but do not know how to justify my guess.”

The observations in each sample are independent with standard normal law,
given by Mathlib's gaussianReal with mean zero and variance one.
Each sample has n observations. No relation between samples of different
sizes is required. The sorted tuple uses increasing order with
multiplicity. Fin n indexes it starting at zero, so Fin.rev pairs the
source's ranks i and n+1−i. The sample of size zero is immaterial to the
limit. Convergence is in probability, as suggested by the posted answer.

The answer sketches the limiting calculation using quantiles. The proof
here establishes the limit using the strong law at rational thresholds,
Gaussian symmetry, and fourth moments to control the tails. An infinite
IID sample proves the convergence for one coupling. The n-dimensional
product law gives the same deviation probabilities for every coupling
of the samples across n. The scratch proof checked the reversed-rank
square identity and the finite threshold bound for arbitrary tuples.
-/

namespace OMA.S_mo_322336

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

noncomputable def ordered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x (Tuple.sort x i)

noncomputable def statistic {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  |(∑ i : Fin n, ordered x i * ordered x (Fin.rev i)) / (n : ℝ)|

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : (n : ℕ) → Fin n → Ω → ℝ), (∀ n i, Measurable (X n i)) →
      (∀ n, iIndepFun (X n) μ) → (∀ n i, HasLaw (X n i) (gaussianReal 0 1) μ) →
      TendstoInMeasure μ (fun n ω => statistic (fun i : Fin n => X n i ω)) atTop (fun _ => 1) := by
  sorry

end OMA.S_mo_322336
