import Mathlib

/-!
# A381423: exponent of the maximal coefficient of the Hermite polynomial

Source: https://oeis.org/A381423
Credit: @marcusbuffett

`a(n)` is the exponent of `x` of the maximal coefficient of the (physicists') Hermite
polynomial `H_n(x) = Σ_{k ≤ n/2} (-1)^k n! (2x)^(n-2k) / (k! (n-2k)!)` (DLMF 18.5.13). The entry's
PARI program returns the smallest exponent attaining the maximum; the entry notes that the
exponent is always unique.

Conjecture (entry comment): the first differences of `a` are either 1 or -3.
-/

namespace OMA.S_oeis_a381423

open Finset

/-- The physicists' Hermite polynomial `H_n`, by its explicit coefficient formula. -/
noncomputable def physicistsHermite (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n / 2 + 1), Polynomial.monomial (n - 2 * k)
    ((-1 : ℚ) ^ k * n.factorial * 2 ^ (n - 2 * k) /
      (k.factorial * (n - 2 * k).factorial))

/-- `j` is the smallest exponent at which `H_n` has its maximal (signed) coefficient. -/
def IsSmallestMax (n j : ℕ) : Prop :=
  j ≤ n ∧ (∀ k, k ≤ n → (physicistsHermite n).coeff k ≤ (physicistsHermite n).coeff j) ∧
    ∀ k, k ≤ n → (physicistsHermite n).coeff k = (physicistsHermite n).coeff j → j ≤ k

theorem main : (∀ n : ℕ, ∃ j : ℕ, IsSmallestMax n j) ∧
    ∀ n j j' : ℕ, IsSmallestMax n j → IsSmallestMax (n + 1) j' →
      (j' : ℤ) - (j : ℤ) = 1 ∨ (j' : ℤ) - (j : ℤ) = -3 := by
  sorry

end OMA.S_oeis_a381423
