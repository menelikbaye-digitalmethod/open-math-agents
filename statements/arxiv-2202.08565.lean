import Mathlib

/-!
# The graded image of Veronese substitution

Stefano Canino and Enrico Carlini, *Complete intersections on Veronese surfaces*,
homogeneous-piece equality in Lemma 2.3(2).
https://arxiv.org/abs/2202.08565

Index the source variables by degree-d monomials in the target variables.
The map sends each source variable to its indexing monomial. Its image
on the homogeneous piece of degree t is precisely the homogeneous piece
of degree td, which componentwise also describes its full graded image.
-/

namespace OMA.S_arxiv_2202_08565

open MvPolynomial

abbrev VeroneseVariables (n d : ℕ) :=
  {a : Fin (n + 1) →₀ ℕ // a.degree = d}

noncomputable def substitution (K : Type*) [Field K] (n d : ℕ) :
    MvPolynomial (VeroneseVariables n d) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval fun a => monomial a.val 1

theorem main : ∀ {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (n d : ℕ) (_hn : 0 < n) (_hd : 0 < d) (t : ℕ),
    (homogeneousSubmodule (VeroneseVariables n d) K t).map
        (substitution K n d).toLinearMap =
      homogeneousSubmodule (Fin (n + 1)) K (t * d) := by
  sorry

end OMA.S_arxiv_2202_08565
