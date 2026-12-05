import Mathlib

/-!
# Galois invariant rational functions and base change

Source: https://mathoverflow.net/questions/247134
Credit: @Aryan-Poonacha

‘Is it true that the equality k(X) = k̄(X_k̄)^G holds. That is any
G-invariant rational function is a rational function defined over k?’
Yes. Take the coordinate domain A of any nonempty affine open of the
variety. Its function field consists of fractions a/b with b ≠ 0.
After scalar extension, use the total ring of fractions so that the
formulation also covers several geometric components. Both equalities
of fractions below are written by clearing their regular denominators.
No asks are omitted. There was no posted answer. The comments were read
on 2026-11-29. The answer yes follows the comment by Daniel Loughran on
2016-08-09. The formulation and proof are this submission's own.
-/

namespace OMA.S_mo_247134

open scoped TensorProduct

theorem main :
    ∀ (k : Type*) [Field k] [PerfectField k] (A : Type*) [CommRing A]
      [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
      (p q : A ⊗[k] AlgebraicClosure k), q ∈ nonZeroDivisors _ →
      ((∀ g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
        Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom p * q =
          p * Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom q) ↔
        ∃ a b : A, b ≠ 0 ∧
          p * algebraMap A (A ⊗[k] AlgebraicClosure k) b =
          q * algebraMap A (A ⊗[k] AlgebraicClosure k) a) := by
  sorry

end OMA.S_mo_247134
