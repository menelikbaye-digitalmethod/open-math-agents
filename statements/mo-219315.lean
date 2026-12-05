import Mathlib

/-!
# Aligned roots of irreducible polynomials

Source: https://mathoverflow.net/questions/219315
Credit: @zarnab222-dev

The question asks whether an irreducible polynomial can have many collinear roots on a line other
than the axes, and first remarks: if we take for instance a Chebyshev polynomial T_k(x^n - 1), we
get trivially k roots on each of the n rays from O through each n-th root of unity. Stated here:
for all k, n >= 1 and every complex n-th root of unity w, the polynomial T_k(X^n - 1) (Mathlib's
Chebyshev polynomial of the first kind, composed with X^n - 1) has k distinct complex roots of
the form r w with r a positive real, i.e. on the open ray from 0 through w.
-/

namespace OMA.S_mo_219315

open Polynomial

theorem main : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ w : ℂ, w ^ n = 1 →
    ∃ S : Finset ℂ, S.card = k ∧ ∀ z ∈ S,
      ((Polynomial.Chebyshev.T ℂ k).comp (X ^ n - 1)).eval z = 0 ∧
        ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * w := by
  sorry

end OMA.S_mo_219315
