import Mathlib

/-!
# How much does Ext tell me about isomorphisms?

Source: https://mathoverflow.net/questions/362977 (DJWilliams, 13 June 2020)
Credit: @sobrien032

Question: "Are $M$ and $N$ isomorphic?"
"If I can find a homomorphism between them which fits into a commutative diagram,
then obviously this is true. But must such a homomorphism exist?"

`main` states both affirmative answers for the two given short exact sequences.

Conventions:
* `R` is an arbitrary unital ring, possibly noncommutative, and the four objects are left
  `R`-modules. The group ring mentioned in the question is a motivating example.
* The two pairs of maps are fixed. `ShortComplex.mk` and `ShortExact` encode the zero
  composites, exactness at the middle objects, injectivity at the left and surjectivity at
  the right. The diagram uses the identity on each common endpoint.
* Only the middle modules are assumed finitely generated (`Module.Finite`) and
  indecomposable (`Indecomposable`, meaning nonzero with no direct sum decomposition into
  two nonzero modules).
* The Ext hypothesis is an isomorphism of additive groups from the first Ext group of
  `Y` into `X` in the category of `R`-modules to `ZMod 2`. A categorical isomorphism of
  modules is an `R`-linear isomorphism.
* Both mathematical questions in the post are included. The later comment discussion of
  `Ext¹ ≅ ℤ/3ℤ` is a follow-up outside the question in the post.

Prior argument: the question comments by spin and diracdeltafunk establish the
claim using the unique nonzero extension class and the nonvanishing of both endpoints.
-/

namespace OMA.S_mo_362977

open CategoryTheory CategoryTheory.Abelian

universe u v

/-- The middle modules are isomorphic, and a linear map commutes with the fixed endpoint maps. -/
theorem main :
    ∀ (R : Type u) [Ring R] (X M N Y : ModuleCat.{max u v} R)
      (iM : X ⟶ M) (qM : M ⟶ Y) (iN : X ⟶ N) (qN : N ⟶ Y)
      (zeroM : iM ≫ qM = 0) (zeroN : iN ≫ qN = 0),
      (ShortComplex.mk iM qM zeroM).ShortExact →
      (ShortComplex.mk iN qN zeroN).ShortExact →
      Module.Finite R M → Module.Finite R N →
      Indecomposable M → Indecomposable N →
      Nonempty (Ext.{max u v} Y X 1 ≃+ ZMod 2) →
      Nonempty (M ≅ N) ∧ ∃ f : M ⟶ N, iM ≫ f = iN ∧ f ≫ qN = qM := by
  sorry

end OMA.S_mo_362977
