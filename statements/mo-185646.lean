import Mathlib

/-!
# Excluding the diagonal in the double-point equations of a parametrization

Source: https://mathoverflow.net/questions/185646

A polynomial parametrization from affine d-space to affine 2n-space maps two
parameter values to the same point exactly when their polynomial coordinate
values agree. The source asks how to exclude s = t when testing for distinct
parameter values mapping to the same point.

Formalization notes:
* Fin d → K represents affine d-space over the ground field K. The 2n
  coordinates of the parametrization are multivariate polynomials over K.
* Add d auxiliary variables u and one polynomial equation
  ∑ i, u i * (s i - t i) = 1.
* The theorem states the precise projection property for this system. A pair
  (s, t) is a pair of distinct parameter values with equal images exactly
  when it extends to a solution of the polynomial equations.
-/

namespace OMA.S_mo_185646

theorem main : ∀ (K : Type*) [Field K] (d n : ℕ)
    (f : Fin (2 * n) → MvPolynomial (Fin d) K) (s t : Fin d → K),
    (s ≠ t ∧ ∀ j, MvPolynomial.eval s (f j) = MvPolynomial.eval t (f j)) ↔
      ∃ u : Fin d → K, (∀ j, MvPolynomial.eval s (f j) = MvPolynomial.eval t (f j)) ∧
        (∑ i, u i * (s i - t i)) = 1 := by
  sorry

end OMA.S_mo_185646
