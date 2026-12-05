import Mathlib

/-!
# Converting right comodules to left comodules via S and S⁻¹

Question: Let `H` be a Hopf algebra with invertible antipode `S`, and let `Δ_R : V → V ⊗ H` be a
right `H`-comodule. Converting `V` to a left `H`-comodule via `v ↦ ∑ S(v₁) ⊗ v₀` or via
`v ↦ ∑ S⁻¹(v₁) ⊗ v₀` yields two left `H`-comodules. Are they isomorphic in general?

Answer: No. There exists a Hopf algebra `H` over `ℚ` with invertible antipode `S` and a right
`H`-comodule `V` whose two induced left `H`-comodules are not isomorphic.

Source: https://mathoverflow.net/questions/496574
-/

namespace OMA.S_mo_496574

open scoped TensorProduct

/-- A right comodule over a coalgebra `H` (over a commutative semiring `R`): an `R`-linear
coaction `Δ_R : V → V ⊗ H` satisfying coassociativity and right counitality. -/
structure RightComodule (R H V : Type*)
    [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid V] [Module R V] where
  coact : V →ₗ[R] V ⊗[R] H
  coassoc :
    (TensorProduct.assoc R V H H).toLinearMap ∘ₗ coact.rTensor H ∘ₗ coact =
      (Coalgebra.comul (R := R)).lTensor V ∘ₗ coact
  counit :
    (Coalgebra.counit (R := R)).lTensor V ∘ₗ coact = (TensorProduct.mk R V R).flip 1

/-- A left comodule over a coalgebra `H` (over a commutative semiring `R`): an `R`-linear
coaction `Δ_L : V → H ⊗ V` satisfying coassociativity and left counitality. -/
structure LeftComodule (R H V : Type*)
    [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid V] [Module R V] where
  coact : V →ₗ[R] H ⊗[R] V
  coassoc :
    (TensorProduct.assoc R H H V).toLinearMap ∘ₗ (Coalgebra.comul (R := R)).rTensor V ∘ₗ coact =
      coact.lTensor H ∘ₗ coact
  counit :
    (Coalgebra.counit (R := R)).rTensor V ∘ₗ coact = TensorProduct.mk R R V 1

/-- An isomorphism of left `H`-comodules: an `R`-linear equivalence intertwining the left
coactions. -/
structure LeftComoduleIso (R H : Type*) {V W : Type*}
    [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (M : LeftComodule R H V) (N : LeftComodule R H W) where
  toLinearEquiv : V ≃ₗ[R] W
  map_coact :
    toLinearEquiv.toLinearMap.lTensor H ∘ₗ M.coact = N.coact ∘ₗ toLinearEquiv.toLinearMap

/-- The linear map `v ↦ ∑ T(v₁) ⊗ v₀` obtained from a right coaction `v ↦ ∑ v₀ ⊗ v₁` and a
linear endomorphism `T : H →ₗ[R] H` (applied with `T = S` or `T = S⁻¹`). -/
noncomputable def coactLeftVia (R H V : Type*)
    [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid V] [Module R V]
    (M : RightComodule R H V) (T : H →ₗ[R] H) : V →ₗ[R] H ⊗[R] V :=
  (TensorProduct.comm R V H).toLinearMap ∘ₗ T.lTensor V ∘ₗ M.coact

/-- There exists a Hopf algebra `H` over `ℚ` with invertible antipode `S` (inverse `S_inv`) and a
right `H`-comodule `M` on a `ℚ`-vector space `V` such that the two induced left `H`-comodules
`v ↦ ∑ S(v₁) ⊗ v₀` and `v ↦ ∑ S⁻¹(v₁) ⊗ v₀` are not isomorphic. -/
theorem main :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℚ H) (S_inv : H →ₗ[ℚ] H),
      HopfAlgebra.antipode ℚ ∘ₗ S_inv = LinearMap.id ∧
      S_inv ∘ₗ HopfAlgebra.antipode ℚ = LinearMap.id ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
        (M : RightComodule ℚ H V) (L₁ L₂ : LeftComodule ℚ H V),
        L₁.coact = coactLeftVia ℚ H V M (HopfAlgebra.antipode ℚ) ∧
        L₂.coact = coactLeftVia ℚ H V M S_inv ∧
        ¬ Nonempty (LeftComoduleIso ℚ H L₁ L₂) := by
  sorry

end OMA.S_mo_496574
