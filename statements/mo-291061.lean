import Mathlib

/-!
# Structure of `Hom(L₁, L₂)`, where `Lᵢ` are distributive lattices

Source: https://mathoverflow.net/questions/291061
Credit: @yhay81

The question asks whether the set `Hom(L₁, L₂)` of homomorphisms between distributive lattices
can be made into a lattice naturally. An answer proposes the pointwise join
`(f ⊔ g)(x) = f(x) ⊔ g(x)` (as for monotone maps from a poset into a lattice). A comment on
that answer points out that for maps preserving finite meets and joins this pointwise join need
not be a lattice homomorphism again, since `(f(x) ⊓ f(y)) ⊔ (g(x) ⊓ g(y))` need not equal
`(f(x) ⊔ g(x)) ⊓ (f(y) ⊔ g(y))`.

Stated here: the claim that the pointwise join of two lattice homomorphisms between
distributive lattices is always a lattice homomorphism. The comment says it is false, so the
statement is expected to be false.

Not stated here: the positive part of the answer about monotone maps from a poset into a
lattice, the order isomorphism with Priestley duals mentioned in another comment, and the
question about function rings `R[L]`.
-/

namespace OMA.S_mo_291061

/-- For distributive lattices `L₁` and `L₂`, the pointwise join of two lattice homomorphisms
`L₁ → L₂` is again a lattice homomorphism. -/
theorem main : ∀ (L₁ L₂ : Type) [DistribLattice L₁] [DistribLattice L₂]
    (f g : LatticeHom L₁ L₂), ∃ h : LatticeHom L₁ L₂, ∀ x, h x = f x ⊔ g x := by
  sorry

end OMA.S_mo_291061
