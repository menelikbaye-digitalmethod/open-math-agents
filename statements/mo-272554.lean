import Mathlib

/-! # Mysterious connection between homotopy and cohomotopy groups in small dimensions
https://mathoverflow.net/questions/272554

The unbased Fact 0 is false: more generally evaluation at a point classifies
free homotopy classes into any discrete space, for a connected source.
With the image of the basepoint fixed there is only one map.
-/
namespace OMA.S_mo_272554

theorem main : ∀ (X D : Type*) [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace D] [DiscreteTopology D] (x : X),
    (∀ f : C(X,D), f = ContinuousMap.const X (f x)) ∧
    (∀ f g : C(X,D), f.Homotopic g ↔ f x = g x) ∧
    (∀ d : D, ∃ f : C(X,D), f x = d) := by sorry

end OMA.S_mo_272554
