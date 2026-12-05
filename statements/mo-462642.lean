import Mathlib

/-!
# Left invariance under a closed unimodular normal subgroup implies right invariance

Source: https://mathoverflow.net/questions/462642
Credit: Sudharsan Rajendiran

Question (MathOverflow 462642): let G be a locally compact group and N a closed unimodular
normal subgroup. If μ is a Borel probability measure on G which is left N-invariant, does it
follow that μ is right N-invariant? The only answer answers yes (proving the Haar measure
analogue); we state the affirmative answer for probability measures as asked.

Formalization conventions:
* G is a Hausdorff locally compact topological group with its Borel σ-algebra.
* N is a closed normal subgroup; unimodular means every left Haar measure on N (with the
  subspace topology and its Borel σ-algebra) is also right invariant.
* μ is left (right) N-invariant if its pushforward under g ↦ n * g (g ↦ g * n) is μ for
  every n ∈ N.
-/

namespace OMA.S_mo_462642

open MeasureTheory

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (N : Subgroup G), N.Normal → IsClosed (N : Set G) →
      (∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant) →
      ∀ μ : Measure G, IsProbabilityMeasure μ →
        (∀ n ∈ N, μ.map (fun g => n * g) = μ) →
        ∀ n ∈ N, μ.map (fun g => g * n) = μ := by
  sorry

end OMA.S_mo_462642
