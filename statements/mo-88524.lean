import Mathlib

/-!
# Bounding the degrees in a Bezout relation for integer polynomials

Source: https://mathoverflow.net/questions/88524
Credit: @zarnab222-dev

The question notes that over Z[X] the degrees of Bezout coefficients cannot be bounded in terms
of the degrees of A and B, with the example: for two integers p > 1 and d > 1 the polynomials
A = 1 - pX and B = p^d X do generate Z[X] for one can take U_0 = 1 + pX + ... + p^(d-1) X^(d-1)
and V_0 = X^(d-1); moreover, any such Bezout identity in Z[X] must have U and V with at least these
degrees. Stated here: both assertions, A U_0 + B V_0 = 1, and every U, V in Z[X] with
A U + B V = 1 have natDegree U >= d - 1 and natDegree V >= d - 1.
-/

namespace OMA.S_mo_88524

open Polynomial

theorem main : ∀ p d : ℕ, 1 < p → 1 < d →
    ((1 - C (p : ℤ) * X) * (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) +
        C ((p : ℤ) ^ d) * X * X ^ (d - 1) = 1) ∧
    ∀ U V : ℤ[X], (1 - C (p : ℤ) * X) * U + C ((p : ℤ) ^ d) * X * V = 1 →
      d - 1 ≤ U.natDegree ∧ d - 1 ≤ V.natDegree := by
  sorry

end OMA.S_mo_88524
