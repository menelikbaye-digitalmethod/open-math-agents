import Mathlib

/-!
# A087107: Bala's formula for the coefficients of the sums of powers of tetrahedral numbers

Source: https://oeis.org/A087107
Credit: @ivillar

Status: known result (Peter Bala, conjectured Nov 26 2017; Bala, Mar 11 2018: the conjectures are correct)

A087107 (offset 1): the p-th row (p ≥ 1) lists a(i, p) for i = 1..3p-2, where a(i, p) satisfies
Sum_{i=1..n} C(i+2,3)^p = 4*C(n+3,4) * Sum_{i=1..3p-2} a(i,p)*C(n-1,i-1)/(i+3);
rows 1; 1, 3, 3, 1; 1, 15, 69, 147, 162, 90, 20; ...

Conjecture (Peter Bala, Nov 26 2017), with row and column indices starting at 0, so that
T(n, k) = a(k+1, n+1): T(n,k) = Sum_{j=0..k} (-1)^(k+j)*C(k,j)*C(j+3,3)^n.

Formalization: a table c(i, p) of rationals has the defining property of row p (`IsRow c p`) when
the displayed identity holds for every n ≥ 1. `main` states, for every p ≥ 1, that a table has this
property exactly when its entries a(i, p), 1 ≤ i ≤ 3p-2, are given by Bala's formula,
a(i, p) = T(p-1, i-1). So the rows of A087107 are well defined and Bala's formula gives them.
-/

namespace OMA.S_oeis_a087107

/-- Bala's formula T(n, k) = Sum_{j=0..k} (-1)^(k+j) C(k,j) C(j+3,3)^n. -/
def bala (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1) ^ (k + j) * (k.choose j : ℤ) * ((j + 3).choose 3 : ℤ) ^ n

/-- The defining identity of row p of A087107, for a table c(i, p). -/
def IsRow (c : ℕ → ℕ → ℚ) (p : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.Icc 1 n, (((i + 2).choose 3 : ℕ) : ℚ) ^ p =
      4 * (((n + 3).choose 4 : ℕ) : ℚ) *
        ∑ i ∈ Finset.Icc 1 (3 * p - 2), c i p * (((n - 1).choose (i - 1) : ℕ) : ℚ) / ((i : ℚ) + 3)

/-- Bala's formula gives the rows of A087107. -/
theorem main : ∀ (c : ℕ → ℕ → ℚ) (p : ℕ), 1 ≤ p →
    (IsRow c p ↔ ∀ i ∈ Finset.Icc 1 (3 * p - 2), c i p = (bala (p - 1) (i - 1) : ℚ)) := by
  sorry

end OMA.S_oeis_a087107
