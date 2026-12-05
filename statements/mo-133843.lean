import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Homeomorph.Defs

/-!
# Deleting “weak homeomorphism” in a Hilbert space

Source: https://mathoverflow.net/questions/133843

For every infinite-dimensional Hilbert space over the real or complex scalars, the question
asks for a homeomorphism from the space with its weak topology to the subspace obtained by
removing zero. `WeakSpace` carries the topology induced by the continuous linear functionals.
The subtype inherits that topology, and a `Homeomorph` is a bijection continuous in both
directions. The Hilbert space can have arbitrary density character.
-/

namespace OMA.S_mo_133843

universe u

/-- Does deleting zero preserve the weak homeomorphism type of an infinite-dimensional Hilbert space? -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [CompleteSpace H], ¬ FiniteDimensional 𝕜 H →
      Nonempty (WeakSpace 𝕜 H ≃ₜ {x : WeakSpace 𝕜 H // x ≠ 0}) := by
  sorry

end OMA.S_mo_133843
