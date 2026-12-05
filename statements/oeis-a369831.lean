import Mathlib

/-!
# OEIS A369831: distinct permanents of symmetric Toeplitz matrices on 1..n

Source: https://oeis.org/A369831
Credit: Sudharsan Rajendiran

A369831(n) is the number of distinct values of the permanent of an `n X n` symmetric Toeplitz matrix
using the integers `1` to `n`, i.e. whose first row is a permutation of `1, ..., n` (as in the OEIS
programs). The OEIS page gives the conjectured e.g.f. `1/(1 - x) - x^2/2 - x^4/24`. We state it as
an identity of formal power series over `ℚ`, with both sides multiplied by `24 (1 - x)`.

Conventions: for a permutation `σ` of `Fin n`, the first row is `(σ 0 + 1, ..., σ (n-1) + 1)` and the
symmetric Toeplitz matrix has entry `σ (dist i j) + 1` at `(i, j)`, where `dist i j = |i - j|`;
the permanent is `Matrix.permanent`; the e.g.f. is `Sum_n a(n) x^n / n!`.
-/

namespace OMA.S_oeis_a369831

/-- The symmetric Toeplitz matrix with first row `(σ 0 + 1, ..., σ (n-1) + 1)`. -/
def toeplitz {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    ((σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩ : ℕ) : ℤ) + 1

/-- A369831(n): the number of distinct permanents of symmetric Toeplitz matrices whose first row is
a permutation of `1, ..., n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => (toeplitz σ).permanent).card

open PowerSeries in
theorem main :
    24 * (PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)) * (1 - X) =
      24 - (1 - X) * (12 * X ^ 2 + X ^ 4) := by
  sorry

end OMA.S_oeis_a369831
