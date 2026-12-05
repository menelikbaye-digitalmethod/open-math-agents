import Mathlib

/-!
# A266883: Numbers of the form m*(4*m+1)+1, where m = 0,-1,1,-2,2,-3,3,...

Source: https://oeis.org/A266883
Credit: @Squee451

Data (offset 0): 1, 4, 6, 15, 19, 34, 40, 61, 69, 96, 106, 139, 151, 190, 204, 249, 265, 316, ...

Conjecture (Peter Bala, May 10 2025, in the entry's comments): the sequence terms are the
exponents in the expansion of Sum_{n >= 1} q^n * (Product_{k >= 2*n-1} 1 - q^k) =
q + q^4 + q^6 + q^15 + q^19 + q^34 + ....

Conventions.
* The coefficient of `q^d` in the series only involves the summands with `n ≤ d` and the factors
  with `k ≤ d` (a summand with `n > d` starts at `q^n`, and a factor `1 - q^k` with `k > d` does
  not change coefficients up to `q^d`). `expansionCoeff d` is that coefficient, computed from the
  polynomial `∑_{n=1}^{d} q^n * ∏_{k=2n-1}^{d} (1 - q^k)`; the product is empty, equal to 1, when
  `2n - 1 > d`.
* The statement gives the whole expansion, as displayed in the conjecture: the coefficient of
  `q^d` is 1 when `d = m*(4*m+1)+1` for some integer `m` (positive, zero or negative), and 0
  otherwise.
-/

namespace OMA.S_oeis_a266883

/-- The coefficient of `q^d` in `∑_{n ≥ 1} q^n * ∏_{k ≥ 2n-1} (1 - q^k)`. -/
noncomputable def expansionCoeff (d : ℕ) : ℤ :=
  (∑ n ∈ Finset.Icc 1 d, (Polynomial.X : Polynomial ℤ) ^ n *
    ∏ k ∈ Finset.Icc (2 * n - 1) d, (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff d

theorem main : ∀ d : ℕ,
    ((∃ m : ℤ, (d : ℤ) = m * (4 * m + 1) + 1) → expansionCoeff d = 1) ∧
    ((¬ ∃ m : ℤ, (d : ℤ) = m * (4 * m + 1) + 1) → expansionCoeff d = 0) := by
  sorry

end OMA.S_oeis_a266883
