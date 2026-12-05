import Mathlib

/-!
The question asks for a generalization of Newton's identities, which relate the power sums pⱼ and
the elementary symmetric polynomials eᵢ, to Schur functions. This file states Newton's identities
themselves in n variables over ℚ: k·e_k = (-1)^(k+1) Σ_{i+j=k, i<k} (-1)^i eᵢ pⱼ.

Source: https://mathoverflow.net/questions/311566
-/

namespace OMA.S_mo_311566

/-- Newton's identities for the elementary symmetric polynomials and power sums in n variables. -/
theorem main : ∀ n k : ℕ,
    (k : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ k =
      (-1) ^ (k + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * MvPolynomial.esymm (Fin n) ℚ a.1 * MvPolynomial.psum (Fin n) ℚ a.2 := by
  sorry

end OMA.S_mo_311566
