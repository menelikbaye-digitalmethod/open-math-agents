import Mathlib

/-!
# twists of algebraic groups

Source: https://mathoverflow.net/questions/193949
Credit: @pankajarm

What is stated: For any field `k` and any two affine `k`-algebraic groups (represented by
finitely generated commutative `k`-Hopf algebras `A` and `B`), if their base changes to the
algebraic closure `AlgebraicClosure k` are isomorphic as `AlgebraicClosure k`-bialgebras (hence
as Hopf algebras, since every bialgebra isomorphism of Hopf algebras automatically preserves the
antipode), then there exists a finite intermediate field extension `K` of `AlgebraicClosure k`
over `k` such that `K ⊗[k] A` and `K ⊗[k] B` are isomorphic as `K`-bialgebras.

Reading choices: Affine algebraic groups over `k` are represented contravariantly by their
coordinate rings, which are finitely generated commutative `k`-Hopf algebras (`CommRing`,
`HopfAlgebra k`, `Algebra.FiniteType k`). Base change `G ×_k K` corresponds to `K ⊗[k] A` with
its Mathlib `HopfAlgebra K` (hence `Bialgebra K`) instance, and an isomorphism of algebraic
groups over `K` corresponds to a `K`-bialgebra equivalence `BialgEquiv K (K ⊗[k] A) (K ⊗[k] B)`.
The characteristic-zero assumption mentioned for convenience in the post is not needed, so the
theorem is stated for an arbitrary field `k`.

Asks left out: None; the question asks whether a finite field extension `K/k` splits the twist.

How it is settled: Proved by taking finite `k`-algebra generating sets of `A` and `B`, adjoining
to `k` the finitely many elements of `AlgebraicClosure k` appearing in the images of these
generators under the isomorphism and its inverse, and restricting the isomorphism to the
resulting finite intermediate field `K`.
-/

namespace OMA.S_mo_193949

open scoped TensorProduct

theorem main :
    ∀ (k : Type) [Field k]
      (A B : Type) [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B],
      Algebra.FiniteType k A → Algebra.FiniteType k B →
      Nonempty ((AlgebraicClosure k ⊗[k] A) ≃ₐc[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] B)) →
      ∃ (K : IntermediateField k (AlgebraicClosure k)),
        Module.Finite k K ∧ Nonempty ((K ⊗[k] A) ≃ₐc[K] (K ⊗[k] B)) := by
  sorry

end OMA.S_mo_193949
