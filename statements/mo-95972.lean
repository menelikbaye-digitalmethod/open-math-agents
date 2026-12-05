import Mathlib

/-!
# Maximal submodules and the hom-order

Source: https://mathoverflow.net/questions/95972

Let `R` be a finite dimensional algebra over a field `k` (the asker confirms this setting in a
comment). For `d`-dimensional `R`-modules `M` and `N`, write `M ≤hom N` if
`dim_k Hom_R(X, M) ≤ dim_k Hom_R(X, N)` for every finite dimensional `R`-module `X`; this is the
hom-order on `d`-dimensional modules. The question asks: if `M ≤hom N` and `M₁` is a maximal
submodule of `M`, is there a maximal submodule `N₁` of `N` with `M₁ ≤hom N₁`? (The post then turns
to the dimensions of endomorphism rings of maximal submodules; that part is not formalized.) `main`
states the answer yes. A disproof is a finite dimensional algebra with modules `M ≤hom N` and a
maximal submodule `M₁` of `M` such that `M₁ ≤hom N₁` fails for every maximal submodule `N₁` of `N`.

Formalization: `HomLE k R M N` is the hom-order: `M` and `N` have the same `k`-dimension and
`finrank k (X →ₗ[R] M) ≤ finrank k (X →ₗ[R] N)` for every finite dimensional `R`-module `X`. Every
module carries the `k`-structure obtained through `R` (`IsScalarTower k R _`), and `X →ₗ[R] M` is a
`k`-vector space through it. Maximal submodules are the coatoms of the submodule lattice, with the
module structures that submodules inherit. Algebras and modules range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_95972

def HomLE (k R : Type) [Field k] [Ring R] [Algebra k R]
    (M N : Type) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] : Prop :=
  Module.finrank k M = Module.finrank k N ∧
    ∀ (X : Type) [AddCommGroup X] [Module R X] [Module k X] [IsScalarTower k R X],
      FiniteDimensional k X →
        Module.finrank k (X →ₗ[R] M) ≤ Module.finrank k (X →ₗ[R] N)

theorem main : ∀ (k R : Type) [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    (M N : Type) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [FiniteDimensional k M] [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    [FiniteDimensional k N], HomLE k R M N →
      ∀ M₁ : Submodule R M, IsCoatom M₁ →
        ∃ N₁ : Submodule R N, IsCoatom N₁ ∧ HomLE k R M₁ N₁ := by
  sorry

end OMA.S_mo_95972
