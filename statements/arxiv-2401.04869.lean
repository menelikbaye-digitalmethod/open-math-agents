import Mathlib

/-!
# Polynomials in z and its conjugate with infinitely many zeros on the unit circle

Source: https://arxiv.org/abs/2401.04869, Lemma 3 (Trieu Le, Tomas Miguel Rodriguez and
Sönmez Şahutoğlu, "On compactness of products of Toeplitz operators")

Let f be a polynomial in z and the conjugate of z with complex coefficients. If f vanishes at
infinitely many points of the unit circle, then there is a polynomial g in z and the conjugate
of z such that f(z) = (1 - |z|^2) g(z) for every complex z. In particular f vanishes at every
point of the unit circle.

Modelling notes. A polynomial in z and its conjugate is a two-variable polynomial P over ℂ,
evaluated at the point (z, conj z); the variable 0 stands for z and the variable 1 for its
conjugate. This is an auxiliary lemma of the paper, proved there in full; the paper has no open
question attached to it.
-/

namespace OMA.S_arxiv_2401_04869

open scoped ComplexConjugate

/-- The function z ↦ P(z, conj z) on ℂ defined by a two-variable complex polynomial P. -/
noncomputable def polyFun (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval ![z, conj z] P

theorem main : ∀ P : MvPolynomial (Fin 2) ℂ,
    {ξ : ℂ | ‖ξ‖ = 1 ∧ polyFun P ξ = 0}.Infinite →
    (∃ Q : MvPolynomial (Fin 2) ℂ, ∀ z : ℂ, polyFun P z = (1 - (‖z‖ : ℂ) ^ 2) * polyFun Q z) ∧
      ∀ ξ : ℂ, ‖ξ‖ = 1 → polyFun P ξ = 0 := by
  sorry

end OMA.S_arxiv_2401_04869
