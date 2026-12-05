import Mathlib

/-!
# Second adjoint action on the degree-two symmetric root sum

Valerio Toledano Laredo and Yaping Yang, *The elliptic Casimir connection of a
simple Lie algebra*, Lemma 8.11 in Section 8.3.
https://arxiv.org/abs/1805.12261

The maps u and v give the images of the corresponding monomial currents in
the associative algebra. The adjoint actions used as inputs are Theorem 8.9(1)
and the degree-two instance of equation (42). The lemma transfers the symmetric
root sum from the v currents to the u currents and multiplies it by two.
-/

namespace OMA.S_arxiv_1805_12261

open scoped BigOperators

def adjoint {A : Type*} [Ring A] (e a : A) : A := e * a - a * e

def symmetricProduct {A : Type*} [Ring A] (a b : A) : A := a * b + b * a

theorem main : ∀ {ι L A : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
    [Ring A] [Algebra ℂ A] (rootVector : ι → L) (opposite : ι → ι) (h : L)
    (u v : ℕ → L →ₗ[ℂ] A) (E : A),
    (∀ x, v 0 x = u 0 x) →
    (∀ x, adjoint E (v 0 x) = 0) →
    (∀ x, adjoint E (v 1 x) = u 1 x) →
    (∀ x, adjoint E (u 1 x) = 0) →
    (∀ x, adjoint E (adjoint E (v 2 x)) = (2 : ℕ) • u 2 x) →
    ∀ p q : ℕ, p + q = 2 →
      adjoint E (adjoint E (∑ α : ι,
        symmetricProduct (v p ⁅h, rootVector α⁆) (v q ⁅rootVector (opposite α), h⁆))) =
      (2 : ℕ) • ∑ α : ι,
        symmetricProduct (u p ⁅h, rootVector α⁆) (u q ⁅rootVector (opposite α), h⁆) := by
  sorry

end OMA.S_arxiv_1805_12261
