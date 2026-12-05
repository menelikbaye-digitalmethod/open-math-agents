import Mathlib

/-!
# Coproduct of the second Casimir

D. Khudoteplov and A. Sleptsov, *Diagrammatic technique for Vogel's universality*,
Section 3.5, equation (17).
https://arxiv.org/abs/2605.12911

The coproduct of the quadratic Casimir is the sum of its two separate-factor
contributions and the mixed term with coefficient two. The formula is
stated on the enveloping algebra, so it also applies to the tensor square
of the adjoint representation by applying the corresponding actions.
-/

namespace OMA.S_arxiv_2605_12911

open scoped TensorProduct
open UniversalEnvelopingAlgebra

noncomputable def primitiveCoproduct {L : Type*} [LieRing L] [LieAlgebra ℂ L] :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L := by
  letI : LieRing (UniversalEnvelopingAlgebra ℂ L) := LieRing.ofAssociativeRing
  letI : LieRing (UniversalEnvelopingAlgebra ℂ L ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L) :=
    LieRing.ofAssociativeRing
  exact lift ℂ {
    toLinearMap :=
      (Algebra.TensorProduct.includeLeft.toLinearMap.comp (ι ℂ (L := L)).toLinearMap) +
      (Algebra.TensorProduct.includeRight.toLinearMap.comp (ι ℂ (L := L)).toLinearMap)
    map_lie' := fun {x y} => by
      change ι ℂ ⁅x, y⁆ ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ ⁅x, y⁆ =
        ⁅ι ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ x, ι ℂ y ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ y⁆
      rw [LieHom.map_lie]
      simp only [LieRing.of_associative_ring_bracket, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel }

theorem main :
    ∀ {L I : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype I] (X : Module.Basis I ℂ L),
      primitiveCoproduct (∑ i, ι ℂ (X i) ^ 2) =
        ∑ i, ((ι ℂ (X i) ^ 2) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (ι ℂ (X i) ^ 2) +
          2 • (ι ℂ (X i) ⊗ₜ[ℂ] ι ℂ (X i))) := by
  sorry

end OMA.S_arxiv_2605_12911
