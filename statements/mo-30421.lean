import Mathlib
/-! # In which categories is every coalgebra a sum of its finite-dimensional subcoalgebras?
https://mathoverflow.net/questions/30421

Transfer from vector spaces to representations of any finite group with the diagonal tensor product. The premise is the ordinary fundamental theorem, in elementwise form. -/
namespace OMA.S_mo_30421
open TensorProduct
universe u
noncomputable def stable (K V : Type u) [Field K] [AddCommGroup V] [Module K V] [Coalgebra K V] (S : Submodule K V) : Prop :=
  ∀ x ∈ S, Coalgebra.comul (R := K) x ∈ LinearMap.range (TensorProduct.map S.subtype S.subtype)
theorem main : ∀ (K : Type u) [Field K],
  (∀ (V : Type u) [AddCommGroup V] [Module K V] [Coalgebra K V] (x : V), ∃ S : Submodule K V, Module.Finite K S ∧ stable K V S ∧ x ∈ S) →
  ∀ (G V : Type u) [Group G] [Finite G] [AddCommGroup V] [Module K V] [Coalgebra K V]
    (ρ : G →* (V ≃ₗ[K] V)),
    (∀ g x, Coalgebra.counit (R := K) (ρ g x) = Coalgebra.counit (R := K) x) →
    (∀ g x, Coalgebra.comul (R := K) (ρ g x) = TensorProduct.map (ρ g).toLinearMap (ρ g).toLinearMap (Coalgebra.comul (R := K) x)) →
    ∀ x : V, ∃ S : Submodule K V, Module.Finite K S ∧ stable K V S ∧ (∀ g y, y ∈ S → ρ g y ∈ S) ∧ x ∈ S := by sorry
end OMA.S_mo_30421
