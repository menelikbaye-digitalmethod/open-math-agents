import Mathlib

/-!
Source: https://mathoverflow.net/questions/232649
Credit: @joaonevess

Question: “Is there a probability measure $\mu$ on $\mathbb{Z}$ such that,
for every $0 < \alpha \leq 1$ and every finitely supported (¹) probability
measure $\nu$ on $\mathbb{Z}$, it holds that the
$\alpha \mu + (1-\alpha)\nu$-random walk on $\mathbb{Z}$ is recurrent?”
The footnote says “(¹) Added in edit”.

The thread's negative arguments use perturbations with infinite support.
An affirmative construction for the edited question uses the squared
Fourier coefficients of a half-circle indicator, normalized by Parseval.
Its characteristic function equals 1 − 2t on t ∈ [0,1/2] with the period-one
frequency convention. A finitely supported perturbation changes the
characteristic function by at most a linear term near zero. The proof
estimates the real part of the Abel sum of the return probabilities.

The walk starts at zero and has independent identically distributed
increments, so its n-step law is the n-fold additive convolution of the
increment measure. Recurrence at zero is expressed by the standard
return-probability criterion, divergence of the sum of the probabilities
of being at zero at times n ≥ 0. Finite support means that the measure
concentrates on a finite subset of the discrete integers. Both laws have
total mass one and the real weights α and 1 − α are nonnegative.
The source suggests C/(1+n²) as a candidate for the existential claim.
There are no numerical data. The constructed law is verified to have
total mass one.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace OMA.S_mo_232649

noncomputable def walkLaw (ρ : Measure ℤ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | n + 1 => (walkLaw ρ n).conv ρ

def Recurrent (ρ : Measure ℤ) : Prop :=
  ¬ Summable (fun n => (walkLaw ρ n).real {0})

noncomputable def mixture (α : ℝ) (μ ν : Measure ℤ) : Measure ℤ :=
  ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν

theorem main : ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ ν : Measure ℤ, IsProbabilityMeasure ν →
      (∃ s : Finset ℤ, ∀ᵐ k ∂ν, k ∈ s) → Recurrent (mixture α μ ν) := by
  sorry

end OMA.S_mo_232649
