import Mathlib

/-!
The question asks how to express a symmetric function in the power-sum basis. Over ℚ this rests on
Newton's identities, stated here in n variables: k·e_k = (−1)^(k+1) Σ_{i+j=k, i<k} (−1)^i e_i p_j,
relating the elementary symmetric polynomials e_i and the power sums p_j.

Source: https://mathoverflow.net/questions/410046
-/

namespace OMA.S_mo_410046

open MvPolynomial Finset

/-- Newton's identities. -/
theorem main : ∀ (n k : ℕ), (k : MvPolynomial (Fin n) ℚ) * esymm (Fin n) ℚ k =
    (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
      (-1) ^ a.1 * esymm (Fin n) ℚ a.1 * psum (Fin n) ℚ a.2 := by
  sorry

end OMA.S_mo_410046
