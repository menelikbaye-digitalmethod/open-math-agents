import Mathlib

/-!
# OEIS A215616

From Wendt's determinant `A048954(m)`, compute `(-A048954(2*n)/3)^(1/3)`.

Here `A048954(m)` is the determinant of the `m x m` circulant matrix `C(m)` whose first row is
`[binomial(m, 0), binomial(m, 1), ..., binomial(m, m - 1)]`, with subsequent rows obtained by
cyclically shifting the previous row one place to the right.

Offset: `1, 2`
DATA: `1, 5, 0, 765, 41261, 0, 1175731456, 804611664045, 0, 4133434158867578125, ...`

Conjecture (OEIS A215616 comment):
It is known that `3` divides `A048954(2*n)`. It is conjectured that the quotient is a perfect cube.
-/

namespace OMA.S_oeis_a215616

/-- Wendt's determinant `A048954(m)`: the determinant of the `m x m` circulant matrix
with `(i, j)` entry `binomial(m, (j - i) mod m)`. -/
def wendtDet (m : ℕ) : ℤ :=
  (Matrix.of (fun i j : Fin m => (Nat.choose m ((j.1 + m - i.1) % m) : ℤ))).det

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (3 : ℤ) ∣ wendtDet (2 * n) ∧ ∃ c : ℤ, -wendtDet (2 * n) / 3 = c ^ 3 := by
  sorry

end OMA.S_oeis_a215616
