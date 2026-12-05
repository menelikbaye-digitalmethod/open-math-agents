import Mathlib

/-!
# Maps from a diagonalizable group to a vector group

Hyuk Jun Kweon, *A Uniform Construction of Cohomology Theories of Varieties via
Fundamental Groupoids*, Lemma 7.15. https://arxiv.org/abs/2602.12718

Every homomorphism from the diagonalizable group of an abelian group to
the vector group of a vector space is trivial after any scalar extension.
Contravariantly this says every bialgebra homomorphism from the symmetric
algebra to the group algebra factors through the counit and unit.
-/

namespace OMA.S_arxiv_2602_12718

open scoped TensorProduct

theorem main : ∀ (k R D V : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing R] [Algebra k R] [CommGroup D] [AddCommGroup V] [Module k V]
    (f : SymmetricAlgebra R (R ⊗[k] V) →ₐc[R] MonoidAlgebra R D),
    (f : SymmetricAlgebra R (R ⊗[k] V) →ₐ[R] MonoidAlgebra R D) =
      (Algebra.ofId R (MonoidAlgebra R D)).comp SymmetricAlgebra.algebraMapInv := by
  sorry

end OMA.S_arxiv_2602_12718
