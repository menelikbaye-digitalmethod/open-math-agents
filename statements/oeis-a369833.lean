import Mathlib

/-!
# OEIS A369833: distinct permanents of symmetric Toeplitz matrices on the first n primes

Source: https://oeis.org/A369833
Credit: Sudharsan Rajendiran

A369833(n) is the number of distinct values of the permanent of an `n X n` symmetric Toeplitz matrix
using the first `n` prime numbers, i.e. whose first row is a permutation of the first `n` primes (as
in the OEIS programs). The OEIS page gives the conjectured e.g.f. `1/(1 - x) - x^2/2`. We state it as
an identity of formal power series over `ℚ`, with both sides multiplied by `2 (1 - x)`.

Conventions: for a permutation `σ` of `Fin n`, the first row is `(p(σ 0), ..., p(σ (n-1)))`, where `p k` is the
`k`-th prime counting from `p 0 = 2` (`Nat.nth Nat.Prime k`), and the symmetric Toeplitz matrix has
entry `p (σ (dist i j))` at `(i, j)`, where `dist i j = |i - j|`;
the permanent is `Matrix.permanent`; the e.g.f. is `Sum_n a(n) x^n / n!`.
-/

namespace OMA.S_oeis_a369833

/-- The symmetric Toeplitz matrix with first row `(p(σ 0), ..., p(σ (n-1)))`, `p k` the `k`-th prime
(0-indexed). -/
noncomputable def toeplitz {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    ((Nat.nth Nat.Prime (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩ : ℕ) : ℕ) : ℤ)

/-- A369833(n): the number of distinct permanents of symmetric Toeplitz matrices whose first row is
a permutation of the first `n` primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => (toeplitz σ).permanent).card

open PowerSeries in
theorem main :
    2 * (PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)) * (1 - X) =
      2 - (1 - X) * X ^ 2 := by
  sorry

end OMA.S_oeis_a369833
