import Mathlib
/-! # Stack of smooth fiber bundles with fiber F
https://mathoverflow.net/questions/472025

An affirmative example for the existential question is the one-point manifold.
A locally trivial smooth projection with point fiber is equivalently a smooth bijection
admitting local smooth sections (the sections are the local trivializations).
We express the presentation by the unit groupoid of the point concretely:
every base has an object, and over every base map there is exactly one bundle
map. These maps are cartesian since the projections are diffeomorphisms.
-/
namespace OMA.S_mo_472025
open scoped ContDiff Manifold Topology
structure Mfd where
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  X : Type
  [top : TopologicalSpace X]
  [chart : ChartedSpace V X]
  [smooth : IsManifold 𝓘(ℝ,V) ∞ X]
  [haus : T2Space X]
  [count : SecondCountableTopology X]
instance (M : Mfd) : NormedAddCommGroup M.V := M.ng
instance (M : Mfd) : NormedSpace ℝ M.V := M.ns
instance (M : Mfd) : FiniteDimensional ℝ M.V := M.fd
instance (M : Mfd) : TopologicalSpace M.X := M.top
instance (M : Mfd) : ChartedSpace M.V M.X := M.chart
instance (M : Mfd) : IsManifold 𝓘(ℝ,M.V) ∞ M.X := M.smooth
instance (M : Mfd) : T2Space M.X := M.haus
instance (M : Mfd) : SecondCountableTopology M.X := M.count
structure PointBundle (B : Mfd) where
  E : Mfd
  p : E.X → B.X
  sm : ContMDiff 𝓘(ℝ,E.V) 𝓘(ℝ,B.V) ∞ p
  inj : Function.Injective p
  localSec : ∀ b : B.X, ∃ U : Set B.X, IsOpen U ∧ b ∈ U ∧ ∃ s : B.X → E.X, ContMDiffOn 𝓘(ℝ,B.V) 𝓘(ℝ,E.V) ∞ s U ∧ ∀ x ∈ U, p (s x) = x

theorem main : (∀ B : Mfd, Nonempty (PointBundle B)) ∧
  (∀ (B : Mfd) (P : PointBundle B), ∃ d : Diffeomorph 𝓘(ℝ,P.E.V) 𝓘(ℝ,B.V) P.E.X B.X ∞, ⇑d = P.p) ∧
  (∀ (A B : Mfd) (P : PointBundle A) (Q : PointBundle B) (f : A.X → B.X), ContMDiff 𝓘(ℝ,A.V) 𝓘(ℝ,B.V) ∞ f → ∃! g : P.E.X → Q.E.X, ContMDiff 𝓘(ℝ,P.E.V) 𝓘(ℝ,Q.E.V) ∞ g ∧ Q.p ∘ g = f ∘ P.p) := by sorry
end OMA.S_mo_472025
