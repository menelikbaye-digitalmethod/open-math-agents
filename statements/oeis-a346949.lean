import Mathlib

/-!
# A346949: Value of the permanent of the matrix [1-zeta^{j-k}]_{1<=j,k<=2n}, where zeta is any
primitive 2n-th root of unity.

Source: https://oeis.org/A346949
Credit: @Squee451

Data (offset 1): 4, 48, 1440, 80640, 7257600, 958003200, 174356582400, 41845579776000, ...

Conjecture (in the entry's comments; the entry is by Zhi-Wei Sun, Aug 08 2021): Let zeta be a
primitive 2n-th root of unity. Then the sum of those Product_{j=1..2n}(1-zeta^{j-f(j)})^{-1} with f
over all the derangements of {1,...,2n} has the exact value ((2n-1)!!/2^n)^2.
(For n = 1: zeta = -1, the only derangement swaps 1 and 2, and the product is (1/2)*(1/2) = 1/4.)

Conventions.
* `zeta` is a complex primitive `2n`-th root of unity, `n ≥ 1`.
* The index set is `Fin (2n) = {0, ..., 2n-1}`; only the differences `j - f(j)` matter, and they
  are integer exponents, so no subtraction is truncated.
* A derangement is a permutation without fixed points; for such `f` every factor
  `1 - zeta^(j - f(j))` is nonzero.
* `(2n-1)!!` is Mathlib's `Nat.doubleFactorial (2n-1)`.
-/

namespace OMA.S_oeis_a346949

open Nat in
/-- The sum over the derangements `f` of `Fin (2n)` of `∏_j (1 - ζ^(j - f j))⁻¹`. -/
noncomputable def derangementSum (n : ℕ) (ζ : ℂ) : ℂ :=
  ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun f => ∀ j, f j ≠ j),
    ∏ j : Fin (2 * n), (1 - ζ ^ ((j.val : ℤ) - ((f j).val : ℤ)))⁻¹

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * n) →
    derangementSum n ζ = (((2 * n - 1).doubleFactorial : ℂ) / 2 ^ n) ^ 2 := by
  sorry

end OMA.S_oeis_a346949
