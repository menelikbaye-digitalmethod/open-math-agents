import Mathlib

/-!
# OEIS A141781: composite terms of A120292 are semiprime

Source: https://oeis.org/A141781
Credit: @max-otc

Claim (conjecture): every composite term of A120292 is a semiprime.
Conventions: A120292(n), n ≥ 1, is the absolute value of the numerator of the determinant of the
n×n rational matrix with M[i,j] = p_i/(1+p_i) if i = j and 1 otherwise, where p_i is the i-th prime.
A term is composite if it is greater than 1 and not prime; semiprime means exactly two prime
factors counted with multiplicity.
-/

namespace OMA.S_oeis_a141781

/-- A120292(n): absolute value of the numerator of the determinant of the n×n matrix with diagonal
entries prime(i)/(1+prime(i)) and all other entries 1 (rows indexed from 0, so prime(i) is
`Nat.nth Nat.Prime (i-1)` in 1-based indexing). -/
noncomputable def A120292 (n : ℕ) : ℕ :=
  ((Matrix.of fun i j : Fin n =>
    if i = j then (Nat.nth Nat.Prime (i : ℕ) : ℚ) / (1 + (Nat.nth Nat.Prime (i : ℕ) : ℚ))
    else (1 : ℚ)).det).num.natAbs

theorem main : ∀ n : ℕ, 1 ≤ n → 1 < A120292 n → ¬ (A120292 n).Prime →
    ArithmeticFunction.cardFactors (A120292 n) = 2 := by
  sorry

end OMA.S_oeis_a141781
