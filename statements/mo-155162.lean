import Mathlib

/-!
The question asks about power sums in the theory of Jack symmetric functions. The classical recursion
expressing power sums through elementary symmetric polynomials is stated here, Newton's identities in
the form p_k = (−1)^(k+1) k e_k − Σ_{i+j=k, 0<i<k} (−1)^i e_i p_j.

Source: https://mathoverflow.net/questions/155162
-/

namespace OMA.S_mo_155162

open MvPolynomial Finset

/-- Newton's recursion for power sums. -/
theorem main : ∀ (n k : ℕ), 0 < k → psum (Fin n) ℚ k = (-1) ^ (k + 1) * k * esymm (Fin n) ℚ k -
    ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      (-1) ^ a.fst * esymm (Fin n) ℚ a.1 * psum (Fin n) ℚ a.2 := by
  sorry

end OMA.S_mo_155162
