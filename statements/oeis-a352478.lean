import Mathlib

/-!
# A352478: Toeplitz anti-Hadamard matrices with maximal sum of inverse squared singular values

Source: https://oeis.org/A352478
Credit: @max-otc

Claim: a(1) = 1 and a(3) = 3 are the only odd terms of A352478.
Conventions: offset 1. Matrices are n×n Toeplitz with entries in {0,1}, encoded by a bitmask m < 2^(2n-1). Entry (i,j) is bit (i+n-1-j) of m. Nonsingular matrices only. The sum of the inverse squares of the singular values equals trace((AᵀA)⁻¹), the sum of squares of the entries of A⁻¹. a(n) counts the nonsingular matrices attaining the maximum of this sum.
Not stated here: the matching of the {0,1} entry convention with the OEIS entry was checked only on a(1) and a(2).
-/

namespace OMA.S_oeis_a352478

open Classical in
/-- The n×n Toeplitz (0,1)-matrix, as a rational matrix, with bitmask m. -/
noncomputable def T (n m : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if m.testBit (i.val + n - 1 - j.val) then 1 else 0

/-- Sum of the inverse squares of singular values: the sum of squares of entries of the inverse. -/
noncomputable def f (n m : ℕ) : ℚ :=
  ∑ i, ∑ j, ((T n m)⁻¹ i j) ^ 2

open Classical in
/-- Masks giving nonsingular Toeplitz matrices of order n. -/
noncomputable def S (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (2 * n - 1))).filter fun m => (T n m).det ≠ 0

open Classical in
/-- a(n): number of nonsingular Toeplitz (0,1)-matrices of order n maximizing f. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((S n).filter fun m => ∀ m' ∈ S n, f n m' ≤ f n m).card

theorem main : ∀ n : ℕ, 1 ≤ n → Odd (a n) → n = 1 ∨ n = 3 := by
  sorry

end OMA.S_oeis_a352478
