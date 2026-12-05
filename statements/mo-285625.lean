import Mathlib

/-!
# Detecting minimal nonfaces by reduced homology

Source: https://mathoverflow.net/questions/285625

The question asks whether the largest size of a minimal nonface can be found
from a homology calculation. For each nonempty vertex subset s, compute the
reduced homology of the induced complex in degree |s| − 2 with coefficients
in 𝔽₂. It is nonzero exactly for minimal nonfaces, so the largest such |s|
gives the requested invariant.
-/

namespace OMA.S_mo_285625

/-- Nonvanishing of reduced homology in degree |s| − 2 in the induced complex
on s. The chain coordinates are indexed by the vertex omitted from each
facet. The coefficient at a face missing i and j in the boundary is
z i + z j. The only possible nonzero boundary in this degree is the boundary
of the full simplex s. When |s| = 1 this is the augmented chain in degree −1. -/
def hasTopReducedHomology {V : Type*} [DecidableEq V]
    (C : Set (Finset V)) (s : Finset V) : Prop :=
  ∃ z : V → ZMod 2,
    z ≠ 0 ∧
      (∀ i, z i ≠ 0 → i ∈ s ∧ s.erase i ∈ C) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i + z j = 0) ∧
      (s ∈ C → z ≠ fun i => if i ∈ s then 1 else 0)

theorem main : ∀ {V : Type*} [DecidableEq V] (C : Set (Finset V))
    (_ : ∀ ⦃t u : Finset V⦄, u ∈ C → t ⊆ u → t ∈ C)
    (s : Finset V) (_ : s.Nonempty),
    (s ∉ C ∧ ∀ t ⊂ s, t ∈ C) ↔ hasTopReducedHomology C s := by
  sorry

end OMA.S_mo_285625
