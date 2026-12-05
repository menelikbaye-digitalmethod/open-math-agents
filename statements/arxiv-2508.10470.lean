import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Path length for an internal metric

Jason Miller and Yizheng Yuan, *Existence and uniqueness of the conformally
covariant geodesic metric on non-simple conformal loop ensemble gaskets*,
Lemma 2.1.
https://arxiv.org/abs/2508.10470

The path lengths are extended nonnegative real numbers. Admissible paths
can use any nonempty compact time interval, so restriction to a
subinterval preserves admissibility.
-/
namespace OMA.S_arxiv_2508_10470

open Set
open scoped ENNReal BigOperators

noncomputable def internalDist {X : Type*} [MetricSpace X] (U : Set X) (x y : X) :
    ℝ≥0∞ :=
  ⨅ a : ℝ, ⨅ b : ℝ, ⨅ p : ℝ → X, ⨅
    (_ : a ≤ b ∧ ContinuousOn p (Icc a b) ∧ MapsTo p (Icc a b) U ∧ p a = x ∧ p b = y),
    eVariationOn p (Icc a b)

noncomputable def internalLength {X : Type*} [MetricSpace X]
    (U : Set X) (p : ℝ → X) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ q : ℕ × {t : ℕ → ℝ // Monotone t ∧ ∀ i, t i ∈ s},
    ∑ i ∈ Finset.range q.1, internalDist U (p (q.2.1 i)) (p (q.2.1 (i + 1)))

theorem main : ∀ {X : Type*} [MetricSpace X] (U : Set X) (p : ℝ → X) (a b : ℝ),
    ContinuousOn p (Icc a b) → MapsTo p (Icc a b) U →
      internalLength U p (Icc a b) = eVariationOn p (Icc a b) := by
  sorry

end OMA.S_arxiv_2508_10470
