import Mathlib

/-!
Source: https://mathoverflow.net/questions/322192
Credit: @joaonevess

The question asks: “Can one have an unconditional upper bound (maybe
something not exponential, but polynomial in ε) for 1 − μ(B^ε) valid
for ‘small’ ε, say for all ε ≤ ε₀′ < ε₀ ?” Its clarification gives the
form “1 − μ(B^ε) ≤ ε poly(ε).”

The set B is Borel in the given metric space and μ is a Borel probability
measure with 0 < μ(B) < 1. Its closed ε-blowup uses the infimum distance
to B. Mathlib's real-valued measure evaluates the probability as a real
number, which is valid because μ is finite. The polynomial has real
coefficients and is fixed as ε varies. The positive cutoff δ is the
question's ε₀′, with ε₀ taken from the displayed example
√(2 log(1 / μ(B))). Both the cutoff and polynomial may depend on the
input metric space, measure and set. The answer below rules out any
positive cutoff, including one chosen with this dependence.

The thread's sole answer (score 1) gives a negative answer via a Gaussian
example. The formal disproof uses two equally weighted atoms at 0 and 1
in the real line, with B = {0}. The proof computes the mass of B and
of every blowup with 0 < ε < 1, both equal to 1/2. Thus the positive
radii themselves give the obstruction, since ε poly(ε) tends to zero.
-/

namespace OMA.S_mo_322192

open MeasureTheory

def blowup {X : Type} [MetricSpace X] (B : Set X) (ε : ℝ) : Set X :=
  {x | Metric.infDist x B ≤ ε}

theorem main :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (B : Set X),
      MeasurableSet B → 0 < μ.real B → μ.real B < 1 →
      ∃ δ : ℝ, 0 < δ ∧ δ < Real.sqrt (2 * Real.log (1 / μ.real B)) ∧
        ∃ p : Polynomial ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          1 - μ.real (blowup B ε) ≤ ε * p.eval ε := by
  sorry

end OMA.S_mo_322192
