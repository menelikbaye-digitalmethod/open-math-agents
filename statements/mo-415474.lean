import Mathlib

/-!
The equal-dimension case in MO 415474 has a simple structural reduction: if W is a quotient of a subspace U of V and V and W have the same finite dimension, both maps must be isomorphisms. For equivariant maps this gives an isomorphism of representations, so the subquotient test reduces to the isomorphism/character test. This theorem proves the finite-dimensional linear-algebra part.
Source: https://mathoverflow.net/questions/415474
-/
namespace OMA.S_mo_415474

theorem main : ∀ {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : U →ₗ[K] V) (g : U →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g) (hd : Module.finrank K V = Module.finrank K W),
    Function.Bijective f ∧ Function.Bijective g := by
  sorry
end OMA.S_mo_415474
