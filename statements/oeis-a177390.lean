import Mathlib

/-!
# A177390 conjecture: triangles J with row n of J^(k*n) equal to (k*n^2 + y)^n

Source: https://oeis.org/A177390
Credit: @max-otc

Claim: for every integer k there is an integer lower-triangular array J (J n m = 0 for m > n)
such that, for all n ≥ 0, the g.f. in y of row n of J^(k*n) is (k*n^2 + y)^n.
Conventions: rows and columns start at 0. Row n of a power of a lower-triangular matrix only
depends on the top-left (n+1)x(n+1) block, so the power is taken on that block, over ℚ
(for negative exponents this is the matrix inverse, which exists iff the diagonal is nonzero).
-/

namespace OMA.S_oeis_a177390

/-- The top-left (n+1)x(n+1) block of J, as a rational matrix. -/
def block (J : ℕ → ℕ → ℤ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => (J i j : ℚ)

theorem main : ∀ k : ℤ, ∃ J : ℕ → ℕ → ℤ,
    (∀ n m : ℕ, n < m → J n m = 0) ∧
    ∀ n : ℕ, ∀ m : Fin (n+1),
      ((block J n) ^ (k * (n : ℤ))) (Fin.last n) m =
        (((Polynomial.C ((k : ℚ) * (n : ℚ)^2) + Polynomial.X) ^ n :
          Polynomial ℚ)).coeff (m : ℕ) := by
  sorry

end OMA.S_oeis_a177390
