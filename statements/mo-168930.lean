import Mathlib

/-!
# The projective tensor square of c₀ and subspaces of C(K)

Source: https://mathoverflow.net/questions/168930
Credit: @lozeio

We use the scalar field of the Banach spaces throughout. On the discrete
space of natural numbers, the continuous functions vanishing at infinity
are exactly the null sequences, with their usual supremum norm.
-/

namespace OMA.S_mo_168930

open scoped TensorProduct ZeroAtInfty

/-- The completed projective tensor product of two copies of c₀. Mathlib
uses the projective seminorm on `PiTensorProduct` before completion. -/
abbrev ProjectiveSquare (𝕜 : Type) [RCLike 𝕜] :=
  UniformSpace.Completion (⨂[𝕜] (_ : Fin 2), C₀(ℕ, 𝕜))

/-- Is the projective square isomorphic to no subspace of C(K), for every
countable compact metric space K? The isomorphisms are bounded and have
bounded inverses on the subspace. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (K : Type) [MetricSpace K] [CompactSpace K]
    [Countable K] (F : Submodule 𝕜 C(K, 𝕜)),
    IsEmpty (ProjectiveSquare 𝕜 ≃L[𝕜] F) := by
  sorry

end OMA.S_mo_168930
