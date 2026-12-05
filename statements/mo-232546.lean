import Mathlib

/-!
# Diameter of the geodesic convex hull in a Hadamard space

MathOverflow question 232546, question 2, by H1ghfiv3
https://mathoverflow.net/questions/232546/convex-hull-and-least-area-discs-in-riemannian-3-manifolds

The metric hypothesis is the CAT(0) squared distance comparison along geodesic
segments. In particular this gives the diameter conclusion in Hadamard
manifolds, the setting of Anton Petrunin's answer. The diameter is extended
valued so unbounded sets are included.
-/

open Set Metric

namespace OMA.S_mo_232546

def GeodesicallyConvex {M : Type*} [MetricSpace M] (S : Set M) : Prop :=
  ∀ ⦃x y z : M⦄, x ∈ S → y ∈ S → dist x z + dist z y = dist x y → z ∈ S

def geodesicHull {M : Type*} [MetricSpace M] (S : Set M) : Set M :=
  ⋂₀ {K | S ⊆ K ∧ GeodesicallyConvex K}

def CATZero {M : Type*} [MetricSpace M] : Prop :=
  (∀ (x y : M) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ z, dist x z = t * dist x y ∧ dist z y = (1 - t) * dist x y) ∧
  (∀ (x y z c : M) (t : ℝ), 0 ≤ t → t ≤ 1 →
    dist x z = t * dist x y → dist z y = (1 - t) * dist x y →
    dist z c ^ 2 ≤ (1 - t) * dist x c ^ 2 + t * dist y c ^ 2 -
      t * (1 - t) * dist x y ^ 2)

theorem main : ∀ (M : Type*) [MetricSpace M] [CompleteSpace M],
    CATZero (M := M) → ∀ S : Set M, ediam (geodesicHull S) = ediam S := by
  sorry

end OMA.S_mo_232546
