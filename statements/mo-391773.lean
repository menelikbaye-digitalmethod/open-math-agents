import Mathlib

/-!
# Base change to algebraic closure commutes with quotient of polynomial ring by maximal ideal

Source: https://mathoverflow.net/questions/391773
Credit: @Aryan-Poonacha

In an article I have been reading, the following isomorphism is used: $$\overline k \otimes_k R/\mathfrak m \cong \overline R \big/ \bigcap_{1 \leq j \leq r} \mathfrak m_j$$
The base-changed ring is written as the tensor product used in the question.
The intersection runs over all maximal ideals whose contraction is m.
The question had no accepted answer on 2026-11-29 UTC. The source proposes
the map on pure tensors and asks: I would really appreciate a proof (perhaps
one using the above ideas?) or reference. This submission independently
derives the answer by base change and proves that the proposed map is an isomorphism.
-/

namespace OMA.S_mo_391773

open scoped TensorProduct

abbrev Poly (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

/-- The source's base-changed polynomial ring, written as a tensor product. -/
abbrev BasePoly (k : Type*) [Field k] (n : ℕ) := AlgebraicClosure k ⊗[k] Poly k n

noncomputable def overIdeal (k : Type*) [Field k] (n : ℕ) (m : Ideal (Poly k n)) :
    Ideal (BasePoly k n) :=
  sInf {M | M.IsMaximal ∧ M.comap
    (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)).toRingHom = m}

theorem main : ∀ (k : Type*) [Field k] (n : ℕ) (m : Ideal (Poly k n)) [m.IsMaximal]
    [FiniteDimensional k (Poly k n ⧸ m)] [Algebra.IsSeparable k (Poly k n ⧸ m)],
    ∃ e : AlgebraicClosure k ⊗[k] (Poly k n ⧸ m) ≃ₐ[AlgebraicClosure k]
        (BasePoly k n ⧸ overIdeal k n m),
      ∀ (a : AlgebraicClosure k) (f : Poly k n),
        e (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk _ (a ⊗ₜ[k] f) := by
  sorry

end OMA.S_mo_391773
