import Mathlib

/-!
# Generalized symmetric algebras and Dickson algebras over `𝔽_p`

Source: https://mathoverflow.net/questions/20106
Credit: @yhay81

The question starts from "the really well-known fact that `R[x₁, …, xₙ]^{Sₙ}`, where `R` is any
commutative ring, is polynomial on elementary symmetric polynomials", and then asks about rings of
invariants of several collections of variables (diagonal invariants) over `𝔽_p`, and about
analogues of Dickson algebras.

Stated here: the well-known fact. For every commutative ring `R` and every `n`, the `R`-algebra
map from the polynomial ring in `n` variables `e₁, …, eₙ` to the subalgebra of symmetric
polynomials in `x₁, …, xₙ`, sending `eᵢ` to the `i`-th elementary symmetric polynomial, is
bijective.

Not stated here: the questions on diagonal invariants of several collections of variables (and the
claim that these rings are generally not polynomial algebras), and on generalized Dickson algebras.
-/

namespace OMA.S_mo_20106

/-- The symmetric polynomials over any commutative ring `R` form a polynomial algebra on the
elementary symmetric polynomials. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      Function.Bijective
        (MvPolynomial.aeval (fun i : Fin n =>
            (⟨MvPolynomial.esymm (Fin n) R (i + 1), MvPolynomial.esymm_isSymmetric (Fin n) R _⟩ :
              MvPolynomial.symmetricSubalgebra (Fin n) R)) :
          MvPolynomial (Fin n) R →ₐ[R] MvPolynomial.symmetricSubalgebra (Fin n) R) := by
  sorry

end OMA.S_mo_20106
