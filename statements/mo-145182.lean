import Mathlib

namespace OMA.S_mo_145182

open Filter Topology

universe u v

/-- A zero neighborhood containing no nonzero principal left ideal suffices. -/
theorem main : ∀ {R : Type u} [Ring R] [TopologicalSpace R] [IsTopologicalRing R],
    (∃ U ∈ 𝓝 (0 : R), ∀ x : R, (∀ a : R, a * x ∈ U) → x = 0) →
    ∀ {I : Type v} (x : I → R),
      (∀ a : I → R, Summable (fun i => a i * x i)) ↔ (Function.support x).Finite := by sorry

end OMA.S_mo_145182
