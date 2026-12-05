import Mathlib

namespace OMA.S_mo_418902

def invariant {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (rho : G →* Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ g x, x ∈ W → rho g x ∈ W

/-- Source: https://mathoverflow.net/questions/418902
For a finite-dimensional complex normed representation, algebraic and
topological irreducibility coincide: every linear subspace is closed. The
statement does not address the infinite-dimensional comparison. -/
theorem main : ∀ (G V : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (rho : G →* Module.End ℂ V),
    (∀ W : Submodule ℂ V, invariant rho W → W = ⊥ ∨ W = ⊤) ↔
    (∀ W : Submodule ℂ V, IsClosed (W : Set V) → invariant rho W → W = ⊥ ∨ W = ⊤) := by
  sorry

end OMA.S_mo_418902
