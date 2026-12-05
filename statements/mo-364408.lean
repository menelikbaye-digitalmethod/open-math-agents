import Mathlib

/-!
# Link between characters and isotypic components
[Source](https://mathoverflow.net/questions/364408)

For any group representation `ρ : Representation k G M` over a field `k`, the
isotypic component of `ρ.asModule` corresponding to the 1-dimensional trivial
representation equals the invariant subspace `M^G = ρ.invariants`. Moreover,
for any `k`-basis `b` of `ρ.invariants`, each basis vector spans a 1-dimensional
`k[G]`-submodule isomorphic to the trivial representation (hence simple), and
the isotypic component is the internal direct sum of these submodules.
-/

namespace OMA.S_mo_364408

theorem main :
    ∀ {k G M ι : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
      (ρ : Representation k G M) (b : Module.Basis ι k ρ.invariants),
      let T := (Representation.trivial k G k).asModule
      let iso := isotypicComponent (MonoidAlgebra k G) ρ.asModule T
      let L : ι → Submodule (MonoidAlgebra k G) ρ.asModule :=
        fun i => Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm (b i : M)}
      (∀ v : M, ρ.asModuleEquiv.symm v ∈ iso ↔ v ∈ ρ.invariants) ∧
      (∀ i : ι,
        (∀ v : M, ρ.asModuleEquiv.symm v ∈ L i ↔ v ∈ Submodule.span k {(b i : M)}) ∧
        IsSimpleModule (MonoidAlgebra k G) (L i) ∧
        Nonempty (L i ≃ₗ[MonoidAlgebra k G] T)) ∧
      iSupIndep L ∧
      ⨆ i : ι, L i = iso := by
  sorry

end OMA.S_mo_364408
