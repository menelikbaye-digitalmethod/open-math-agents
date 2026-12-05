import Mathlib

/-!
# Extending G-closed sets to permutation bases of a permutation RG-module

Source: https://mathoverflow.net/questions/431352
Credit: @marcusbuffett

An invariant linearly independent set extends exactly when its span has
an invariant direct complement that is a permutation module. The same
criterion applies after restricting the representation to a Sylow subgroup
for the finite-field variant.
-/

namespace OMA.S_mo_431352

def Stable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (B : Set M) : Prop :=
  ∀ g x, x ∈ B → ρ g x ∈ B

def PermutationBasis {R G M : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] (ρ : Representation R G M)
    (B : Set M) (N : Submodule R M) : Prop :=
  Stable ρ B ∧ LinearIndepOn R id B ∧ Submodule.span R B = N

theorem main : ∀ (R G M : Type*) [CommRing R] [Group G] [Finite G]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : Representation R G M),
    (∃ A, PermutationBasis ρ A ⊤) →
    ∀ B : Set M, Stable ρ B → LinearIndepOn R id B → (
      (∃ A : Set M, B ⊆ A ∧ PermutationBasis ρ A ⊤) ↔
        ∃ (N : Submodule R M) (C : Set M),
          IsCompl (Submodule.span R B) N ∧ PermutationBasis ρ C N) := by
  sorry

end OMA.S_mo_431352
