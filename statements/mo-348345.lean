import Mathlib

/-!
# Does the group of homeomorphisms of the Hilbert cube have automatic continuity?

Source: https://mathoverflow.net/questions/348345
Credit: @huddster2000

A topological group has automatic continuity if every homomorphism from it to a second
countable topological group is continuous. The question asks whether the homeomorphism
group of the Hilbert cube `[0,1]^ℕ`, with the compact-open topology, has this property.

The compact-open topology on the homeomorphism group is the topology induced from the
compact-open topology on continuous self-maps via `f ↦ (f : C(Q, Q))`.
-/

namespace OMA.S_mo_348345

/-- The Hilbert cube `[0,1]^ℕ` with the product topology. -/
abbrev HilbertCube := ℕ → unitInterval

/-- The compact-open topology on `Homeo(Q)`. -/
def compactOpenHomeo : TopologicalSpace (HilbertCube ≃ₜ HilbertCube) :=
  TopologicalSpace.induced (fun f => (f : C(HilbertCube, HilbertCube)))
    ContinuousMap.compactOpen

theorem main : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] (f : (HilbertCube ≃ₜ HilbertCube) →* H),
    @Continuous _ _ compactOpenHomeo _ f := by
  sorry

end OMA.S_mo_348345
