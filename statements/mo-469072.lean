import Mathlib

/-!
# For Polish X, Y, L^p(X,Y) is separable

Source: https://mathoverflow.net/questions/469072

The question: let X and Y be Polish spaces, equip X with a Borel probability measure μ_X and Y with
a metric d_Y. Define L^p(X,Y) as the set of all f : X → Y such that f is measurable and
∫_X d(f(x), y₀)^p < ∞ for some y₀ ∈ Y, with the metric
D_p(f, g) = (∫_X d_Y(f(x), g(x))^p dμ_X)^(1/p). The ask: I would like to prove that L^p is
separable.

`main` states that L^p(X,Y) is separable. `LpSet` and `Dp` are the set and the distance of the
source, with the integrals taken as integrals of nonnegative extended real functions.

Reading. The metric on Y is one that induces its Polish topology, and measurable means Borel
measurable. The source does not state the range of p; since it calls D_p a metric, p is read as a
real number with `1 ≤ p`, the standard range. Separable means that some countable subset of
L^p(X,Y) is dense for D_p: every element of L^p(X,Y) is within any positive distance of it.

Asks left out: the remark that L^p(X,Y) is complete and hence Polish, which the source says follows
by a known argument.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_469072

open MeasureTheory

/-- The set L^p(X,Y) of the source. -/
def LpSet {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (p : ℝ) : Set (X → Y) :=
  {f | Measurable f ∧ ∃ y₀ : Y, ∫⁻ x, edist (f x) y₀ ^ p ∂μ < ⊤}

/-- The distance D_p of the source. -/
noncomputable def Dp {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]
    (μ : Measure X) (p : ℝ) (f g : X → Y) : ENNReal :=
  (∫⁻ x, edist (f x) (g x) ^ p ∂μ) ^ (1 / p)

theorem main :
    ∀ (X Y : Type*) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ), 1 ≤ p →
      ∃ S : Set (X → Y), S.Countable ∧ S ⊆ LpSet μ p ∧
        ∀ f ∈ LpSet μ p, ∀ ε : ℝ, 0 < ε → ∃ g ∈ S, Dp μ p f g < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_469072
