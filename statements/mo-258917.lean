import Mathlib

/-!
# Cotensoring by a Hopf Algebra

Source: https://mathoverflow.net/questions/258917
Credit: @Aryan-Poonacha

The source: let `H` be a Hopf algebra with bijective antipode. For a right `H`-comodule
`(V, α_R)` and a left `H`-comodule `(W, α_L)`, the cotensor product is
`V □_H W = ker(α_R ⊗ id - id ⊗ α_L : V ⊗ W → V ⊗ H ⊗ W)`. When does `V □_H H ≃ V` hold?
(The answer: always; the coaction of `V` maps `V` onto `V □_H H`.)

Conventions taken here (the standard reading):
* `H` is a Hopf algebra over a field `k`, `H` is a left comodule over itself through its
  comultiplication, and tensor products are over `k`;
* a right comodule is a vector space `V` with a linear map `ρ : V → V ⊗ H` that is coassociative,
  `(ρ ⊗ id) ∘ ρ = (id ⊗ Δ) ∘ ρ` (up to the associativity isomorphism), and counital,
  `(id ⊗ ε) ∘ ρ = (v ↦ v ⊗ 1)`; a left comodule is the mirror image;
* `≃` is an isomorphism of vector spaces.

Since the answer is that the isomorphism always holds, the statement says so for every right
comodule `V`.
-/

namespace OMA.S_mo_258917

open TensorProduct

/-- `ρ : V → V ⊗ H` makes `V` a right `H`-comodule. -/
def IsRightComodule {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V]
    [Module k V] (ρ : V →ₗ[k] V ⊗[k] H) : Prop :=
  (TensorProduct.assoc k V H H).toLinearMap ∘ₗ ρ.rTensor H ∘ₗ ρ =
      (Coalgebra.comul (R := k) (A := H)).lTensor V ∘ₗ ρ ∧
    (Coalgebra.counit (R := k) (A := H)).lTensor V ∘ₗ ρ = (TensorProduct.mk k V k).flip 1

/-- The cotensor product `V □_H W = ker(α_R ⊗ id - id ⊗ α_L)` of a right comodule `(V, α_R)` and
a left comodule `(W, α_L)`, as a subspace of `V ⊗ W`. -/
def cotensor {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (αR : V →ₗ[k] V ⊗[k] H)
    (αL : W →ₗ[k] H ⊗[k] W) : Submodule k (V ⊗[k] W) :=
  LinearMap.ker ((TensorProduct.assoc k V H W).toLinearMap ∘ₗ αR.rTensor W - αL.lTensor V)

/-- For a Hopf algebra `H` with bijective antipode and every right `H`-comodule `V`,
`V □_H H ≃ V`. -/
theorem main :
    ∀ (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H],
      Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) →
      ∀ (V : Type*) [AddCommGroup V] [Module k V] (ρ : V →ₗ[k] V ⊗[k] H),
        IsRightComodule ρ →
          Nonempty (cotensor ρ (Coalgebra.comul (R := k) (A := H)) ≃ₗ[k] V) := by
  sorry

end OMA.S_mo_258917
