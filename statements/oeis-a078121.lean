import Mathlib

/-!
# OEIS A078121

Name: Infinite lower triangular matrix, M, that satisfies [M^2](i,j) = M(i+1,j+1) for all
i,j>=0 where [M^n](i,j) denotes the element at row i, column j, of the n-th power of matrix M,
with M(0,k)=1 and M(k,k)=1 for all k>=0.

Conjecture (formula section of the entry):
M(n,k) = the coefficient of x^(2^n - 2^(n-k)) in the power series expansion of
1/Product_{j=0..n-k} (1-x^(2^j)) whenever 0<=k<n for all n>0 (conjecture).

Reading: M is a lower triangular integer matrix indexed by i, j >= 0 (M i j = 0 for i < j),
its first column is all ones (the boundary condition of the name, for a lower triangular
matrix, read as M(k,0)=1; the diagonal values M(k,k)=1 then follow from the square condition),
and the square of M, computed with `ltMatPow M 2`, equals M shifted by one row and one column.
The factor 1/(1-x^(2^j)) is written as the power series whose r-th coefficient is 1 when
2^j divides r and 0 otherwise. The claim is that every such M satisfies the formula for all
0 <= k < n.
-/

namespace OMA.S_oeis_a078121

/-- Product of two lower triangular matrices, entry (i, j). -/
def ltMatMul (M N : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (i + 1), M i k * N k j

/-- The m-th power of a lower triangular matrix. -/
def ltMatPow (M : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => if i = j then 1 else 0
  | m + 1, i, j => ltMatMul (ltMatPow M m) M i j

theorem main :
    ∀ M : ℕ → ℕ → ℤ,
      (∀ i j, i < j → M i j = 0) →
      (∀ i, M i 0 = 1) →
      (∀ i j, ltMatPow M 2 i j = M (i + 1) (j + 1)) →
      ∀ n k, k < n →
        M n k = PowerSeries.coeff (2 ^ n - 2 ^ (n - k))
          (∏ j ∈ Finset.range (n - k + 1),
            PowerSeries.mk (fun r => if 2 ^ j ∣ r then (1 : ℤ) else 0)) := by
  sorry

end OMA.S_oeis_a078121
