import Mathlib

/-!
# Polynomial interpolation persists under powers of a Fourier series

Barry Brent, *Finite field models of polynomials interpolating Fourier
coefficients of modular functions for Hecke groups*, Proposition 1.
https://arxiv.org/abs/2206.00642

The input is the coefficientwise polynomial interpolation of the base
series in the Hecke parameter m. Multiply the Fourier series by its
parameter of expansion to shift its simple pole to exponent zero.
For each power k, we obtain one polynomial in m for every coefficient
of the shifted series, and hence for each original exponent n ≥ -k.
The statement applies to both series of Proposition 1.
-/

namespace OMA.S_arxiv_2206_00642

open PowerSeries

theorem main : ∀ J : ℕ → PowerSeries ℚ,
    (∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ m : ℕ, 3 ≤ m →
      coeff n (J m) = P.eval (m : ℚ)) →
    ∀ k n : ℕ, ∃ Q : Polynomial ℚ, ∀ m : ℕ, 3 ≤ m →
      coeff n (J m ^ k) = Q.eval (m : ℚ) := by
  sorry

end OMA.S_arxiv_2206_00642
