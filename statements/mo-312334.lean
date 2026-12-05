import Mathlib

/-!
Source: https://mathoverflow.net/questions/312334
Credit: @joaonevess

Question: “Can we upper bound such a mean difference using the Wasserstein
distance between P and Q, or the Wasserstein distance between P ⊗ Q and P, Q?”
The source allows “regularity conditions, such as Lipschitz continuity, on f.”

P and Q are the laws of the two variables on a common metric space, with
its Borel measurable structure. J is their joint law, specified by its
two marginals, and nonindependence means J differs from P ⊗ Q. Products
use the product measurable space and Mathlib's maximum product metric.
The mean gap is the absolute difference of the two Bochner expectations
of the real-valued f. Integrability under both laws means those
expectations are defined. W₁ is the infimum, over couplings, of the
integral of distance. It is extended-valued, so the bound is stated
without a first-moment restriction and agrees with the usual inequality
when the distance is finite.

The sole answer (score 1) gives the bound Lip(f) W₁(P ⊗ Q,J) and observes
that the distance between P and Q alone does not control the gap, since
P and Q can be equal. Both conclusions are formalized. The first bound
uses any Lipschitz constant K. For the marginal-only alternative, the
claim is that even for a fixed metric space and a fixed 2-Lipschitz f
there need not be any finite-valued bound as a function of W₁(P,Q) alone.
This rules out a bound that may depend on the space or on f but uses
only the distance to summarize the laws.

The proof integrates the Lipschitz inequality against each coupling of
P ⊗ Q and J. For the second conclusion it uses equally weighted atoms
at 0 and t, identical marginals, and the diagonal joint law. For the
fixed function f(x,y) = |x − y|, the gap is t/2 while the marginal
distance is zero. The proof computes both expectations explicitly.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_312334

def IsCoupling {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) (π : Measure (X × X)) : Prop :=
  Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν

noncomputable def W₁ {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (X × X) // IsCoupling μ ν π},
    ∫⁻ x, edist x.1 x.2 ∂π.val

noncomputable def meanGap {X : Type} [MeasurableSpace X]
    (P Q : Measure X) (J : Measure (X × X)) (f : X × X → ℝ) : ℝ :=
  |(∫ x, f x ∂P.prod Q) - ∫ x, f x ∂J|

theorem main :
    (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (J : Measure (X × X)), IsCoupling P Q J → J ≠ P.prod Q →
      ∀ (K : ℝ≥0) (f : X × X → ℝ), LipschitzWith K f →
      Integrable f (P.prod Q) → Integrable f J →
      ENNReal.ofReal (meanGap P Q J f) ≤ K * W₁ (P.prod Q) J) ∧
    (¬ ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X × X → ℝ), LipschitzWith 2 f →
      ∃ B : ℝ≥0∞ → ℝ,
        ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (J : Measure (X × X)), IsCoupling P Q J → J ≠ P.prod Q →
          Integrable f (P.prod Q) → Integrable f J →
          meanGap P Q J f ≤ B (W₁ P Q)) := by
  sorry

end OMA.S_mo_312334
