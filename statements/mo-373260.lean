import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# "Relative compactness of a family of probability measures" and relative compactness & sequential compactness of sets

Source: https://mathoverflow.net/questions/373260 (Hyeon Lee, 4 October 2020).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted): "In Billingsley's textbook, a family of Borel probability measures
$M\subset\mathcal{P}(X)$ is said to be relatively compact if every sequence in $M$ has a
convergent subsequence with limit in $\mathcal{P}(X)$. [...] A set $A\subset X$ is relatively
compact if $\bar{A}$ is compact. [...] Billingsley's relative compactness is different from the
relative compactness in general topology (and also from sequential compactness), so I cannot
see why we say such families of measures are relatively compact."

The precise question behind "why does this deserve the name": does Billingsley's notion
coincide with topological relative compactness (compact closure) in `P(X)` carrying the weak
topology (the topology of convergence in distribution)?

Reading choices:
* `X` is a metric space with its Borel σ-algebra, and `P(X)` is Mathlib's
  `ProbabilityMeasure X` with its topology of weak convergence.
* `X` is assumed separable. This is Billingsley's own standing hypothesis (as the comment
  thread on the question points out), and it is where that thread settles. The non-separable
  case (which involves τ-additivity and consistency questions, see the posted answer) is not
  stated here and is not claimed.
-/

namespace OMA.S_mo_373260

open MeasureTheory Filter Topology

/-- Billingsley's "relative compactness": every sequence in `M` has a subsequence converging
weakly to some element of `P(X)` (the limit need not lie in `M`). -/
def BillingsleyRelCompact {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (M : Set (ProbabilityMeasure X)) : Prop :=
  ∀ μ : ℕ → ProbabilityMeasure X, (∀ n, μ n ∈ M) →
    ∃ ν : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν)

/-- For a separable metric space `X`, Billingsley's relative compactness of `M ⊆ P(X)` is
equivalent to topological relative compactness: the closure of `M` in `P(X)` is compact. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
      [BorelSpace X] (M : Set (ProbabilityMeasure X)),
      BillingsleyRelCompact M ↔ IsCompact (closure M) := by
  sorry

end OMA.S_mo_373260
