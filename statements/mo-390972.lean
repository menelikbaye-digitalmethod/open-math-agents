import Mathlib

/-!
# Relationship between Hausdorff convergence of sets and indicator functions

Source: https://mathoverflow.net/questions/390972
Credit: @harryxo

For a metric space, does the space of continuous maps to the Sierpiński space admit
a topology in which the indicators of the complements of compact sets converge
exactly when the compact sets converge in Hausdorff distance?

`main` asserts that such a topology exists for every metric space. A disproof would
give a metric space for which no such topology exists.

Formalization notes:
* Mathlib models the Sierpiński space by `Prop`, with `True` as the open singleton.
  The continuous map `complementIndicator K` takes the value `True` off `K`, as the
  author clarifies in the comments.
* `Compacts X` includes the empty compact set. Extended Hausdorff distance agrees
  with the usual Hausdorff distance on nonempty compacts and assigns infinite
  distance between the empty set and each nonempty compact.
* The topology is chosen for the whole function space before quantifying over
  the sequence of compact sets and its proposed limit.
-/

open Filter TopologicalSpace Topology

namespace OMA.S_mo_390972

def complementIndicator {X : Type*} [MetricSpace X] (K : Compacts X) : C(X, Prop) where
  toFun x := x ∉ (K : Set X)
  continuous_toFun := isOpen_iff_continuous_mem.mp K.isCompact.isClosed.isOpen_compl

theorem main : ∀ (X : Type*) [MetricSpace X],
    ∃ τ : TopologicalSpace C(X, Prop), ∀ (K : ℕ → Compacts X) (L : Compacts X),
      Tendsto (fun n => complementIndicator (K n)) atTop
          (@nhds _ τ (complementIndicator L)) ↔
        Tendsto (fun n => Metric.hausdorffEDist (K n : Set X) (L : Set X)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_390972
