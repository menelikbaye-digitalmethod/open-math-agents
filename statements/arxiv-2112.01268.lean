import Mathlib

/-!
# The fixed subspace and its invariant symplectic complement

Gwyn Bellamy, Johannes Schmitt, and Ulrich Thiel,
*On Parabolic Subgroups of Symplectic Reflection Groups*, Lemma 2.1.
https://arxiv.org/abs/2112.01268

The subspace fixed by a point stabilizer is symplectic. Its symplectic
orthogonal is the unique invariant complement and is itself symplectic.
The lemma is stated for the stabilizer representation; averaging only uses
that this representation is finite and preserves the symplectic form.
-/

namespace OMA.S_arxiv_2112_01268

theorem main : ∀ (H V : Type) [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V),
    ω.IsAlt → ω.Nondegenerate → (∀ g x y, ω (ρ g x) (ρ g y) = ω x y) →
    let U := ρ.invariants
    let W := ω.orthogonal U
    (ω.restrict U).Nondegenerate ∧ (ω.restrict W).Nondegenerate ∧
      IsCompl U W ∧ (∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W) ∧
      (∀ W' : Submodule ℂ V, IsCompl U W' →
        (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = W) := by
  sorry

end OMA.S_arxiv_2112_01268
