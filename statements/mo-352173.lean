import Mathlib

/-!
# Characters of sets of representations closed under tensor product

Source: https://mathoverflow.net/questions/352173
Credit: @thomasfredrickson

The question: let `R` be the set of all irreducible complex representations of a group `G`,
and let `U ⊆ R` be closed under tensor product (if `ρ, μ ∈ U` then `ρ ⊗ μ = ⊕_i ν_i` with each
`ν_i ∈ U`). With `χ_ρ(g) = Tr ρ(g)`, is it true that `U` is a proper subset of `R` if and only if
there is some `g ≠ 1` in `G` with `χ_ρ(g) = χ_ρ(1)` for all `ρ ∈ U`? The asker expects this for
finite groups and is especially interested in Lie groups. The comments (Geoff Robinson, via
Burnside and Blichfeldt) confirm it for finite groups.

Formalization notes:
* A representation is a complex vector space `V` (any type) with a homomorphism
  `ρ : G →* (V →ₗ[ℂ] V)` (Mathlib's `Representation ℂ G V`). The elements of `R` are the
  finite-dimensional irreducible ones (`IsIrrep`), since characters are traces; `R` is a set of
  isomorphism classes, isomorphism being Mathlib's `Representation.Equiv`.
* `U` is any nonempty set of such representations. Closure under tensor product: for `ρ, μ ∈ U`
  there are finitely many `ν_0, ..., ν_(m-1) ∈ U` with `ρ ⊗ μ` isomorphic to their direct sum
  (Mathlib's `Representation.tprod` and `Representation.directSum`).
* `U` is a proper subset of `R` (as sets of isomorphism classes): some finite-dimensional
  irreducible representation is isomorphic to no member of `U`.
* `G` is an arbitrary group, as in the question; this includes finite groups and Lie groups
  (viewed as groups). Nonemptiness of `U` only rules out the degenerate case `U = ∅`.
-/

namespace OMA.S_mo_352173

/-- A complex representation of `G`: a complex vector space `V` with a linear action `ρ`. -/
structure CRep (G : Type) [Group G] where
  /-- The underlying vector space. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℂ V]
  /-- The action. -/
  ρ : Representation ℂ G V

instance {G : Type} [Group G] (π : CRep G) : AddCommGroup π.V := π.addCommGroup

instance {G : Type} [Group G] (π : CRep G) : Module ℂ π.V := π.module

variable {G : Type} [Group G]

/-- `π` is a finite-dimensional irreducible representation, i.e. an element of `R`. -/
def IsIrrep (π : CRep G) : Prop := FiniteDimensional ℂ π.V ∧ π.ρ.IsIrreducible

/-- Isomorphism of representations. -/
def Iso (π σ : CRep G) : Prop := Nonempty (π.ρ.Equiv σ.ρ)

/-- The character `χ_π(g) = Tr π(g)`. -/
noncomputable def χ (π : CRep G) (g : G) : ℂ := LinearMap.trace ℂ π.V (π.ρ g)

/-- The tensor product `π ⊗ σ`. -/
noncomputable def tensor (π σ : CRep G) : CRep G :=
  { V := TensorProduct ℂ π.V σ.V, ρ := π.ρ.tprod σ.ρ }

/-- The direct sum `⊕_i ν_i` of finitely many representations. -/
noncomputable def dsum {m : ℕ} (ν : Fin m → CRep G) : CRep G :=
  { V := DirectSum (Fin m) fun i => (ν i).V, ρ := Representation.directSum fun i => (ν i).ρ }

theorem main : ∀ (G : Type) [Group G] (U : Set (CRep G)),
    U.Nonempty →
    (∀ π ∈ U, IsIrrep π) →
    (∀ π ∈ U, ∀ μ ∈ U, ∃ (m : ℕ) (ν : Fin m → CRep G),
      (∀ i, ν i ∈ U) ∧ Iso (tensor π μ) (dsum ν)) →
    ((∃ π : CRep G, IsIrrep π ∧ ∀ σ ∈ U, ¬ Iso π σ) ↔
      ∃ g : G, g ≠ 1 ∧ ∀ π ∈ U, χ π g = χ π 1) := by
  sorry

end OMA.S_mo_352173
