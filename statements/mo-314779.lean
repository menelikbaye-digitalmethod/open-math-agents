import Mathlib
/-! # Alternatives to the ring of invariants depicting the orbit closures?
https://mathoverflow.net/questions/314779

We work more generally with the orbit closures of a group acting on a topological space (in particular the complex points with the Zariski topology). The target is the point space of an affine complex scheme.
-/
namespace OMA.S_mo_314779
universe u v
def Closures (G : Type v) (V : Type u) [Group G] [MulAction G V] [TopologicalSpace V] := {s : Set V // ∃ x : V, s = closure (MulAction.orbit G x)}
theorem main : ∀ (G : Type v) (V : Type u) [Group G] [MulAction G V] [TopologicalSpace V], ∃ (R : Type u) (_ : CommRing R) (_ : Algebra ℂ R) (f : Closures G V → PrimeSpectrum R), Function.Injective f ∧ ∀ X Y, X.val ⊆ Y.val ↔ f X ∈ closure ({f Y} : Set (PrimeSpectrum R)) := by sorry
end OMA.S_mo_314779
