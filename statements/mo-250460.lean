import Mathlib

/-!
# MO 250460: Uniqueness of Schur covering groups for non-perfect groups

Source: https://mathoverflow.net/questions/250460

Conjecture: Let `G` be a finite group such that `|M(G)|` is coprime to `|G / G'|`, where `M(G)` is
the Schur multiplier of `G`. Then the Schur covering group of `G` is unique up to isomorphism.

We formalize a stem extension of `G` as a surjective group homomorphism `π : E →* G` with
`π.ker ≤ Subgroup.center E` and `π.ker ≤ commutator E`, and a Schur covering group (stem cover)
of a finite group `G` as a finite stem extension of maximal order among all finite stem extensions
of `G`. By Schur's theorem, the kernel of any Schur covering group of `G` is isomorphic to `M(G)`,
so its cardinality `Nat.card π.ker` equals `|M(G)|`.
-/

namespace OMA.S_mo_250460

/-- A stem extension of `G` is a surjective homomorphism `π : E →* G` whose kernel lies in
both the center and the commutator subgroup of `E`. -/
def IsStemExtension {G E : Type} [Group G] [Group E] (π : E →* G) : Prop :=
  Function.Surjective π ∧ π.ker ≤ Subgroup.center E ∧ π.ker ≤ commutator E

/-- A Schur covering group (stem cover) of a finite group `G` is a finite stem extension of
maximal order among all finite stem extensions of `G`. -/
def IsSchurCover {G E : Type} [Group G] [Group E] [Finite G] [Finite E]
    (π : E →* G) : Prop :=
  IsStemExtension π ∧
    ∀ (E' : Type) [Group E'] [Finite E'] (π' : E' →* G),
      IsStemExtension π' → Nat.card E' ≤ Nat.card E

/-- If `G` is a finite group with `|M(G)|` coprime to `|G / G'|`, then any two Schur covering
groups of `G` are isomorphic. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G]
      (E₁ : Type) [Group E₁] [Finite E₁] (π₁ : E₁ →* G)
      (E₂ : Type) [Group E₂] [Finite E₂] (π₂ : E₂ →* G),
      IsSchurCover π₁ → IsSchurCover π₂ →
      Nat.Coprime (Nat.card π₁.ker) (Nat.card (G ⧸ commutator G)) →
      Nonempty (E₁ ≃* E₂) := by
  sorry

end OMA.S_mo_250460
