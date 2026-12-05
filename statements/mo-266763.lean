import Mathlib
/-! # What exactly is the role of the mysterious manifold underlying the definition of a superspace?
https://mathoverflow.net/questions/266763

Use linear coordinates `e` on the finite Grassmann algebra to test smoothness. The
product on the right has pointwise operations; the equivalence is evaluation itself.
-/
namespace OMA.S_mo_266763
open scoped Manifold ContDiff
abbrev Grass (k : Type*) [Field k] (n : ℕ) := ExteriorAlgebra k (Fin n → k)
theorem main : ∀ (k : Type*) [RCLike k] (V : Type*) [NormedAddCommGroup V] [NormedSpace k V]
    [FiniteDimensional k V], Module.finrank k V = 0 →
    ∀ (B : Type*) [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(k,V) ∞ B]
    (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace k E]
    (e : Grass k n ≃ₗ[k] E),
    DiscreteTopology B ∧ Function.Bijective
      (Subtype.val : {f : B → Grass k n // ContMDiff 𝓘(k,V) 𝓘(k,E) ∞ (e ∘ f)} → (B → Grass k n)) := by sorry
end OMA.S_mo_266763
