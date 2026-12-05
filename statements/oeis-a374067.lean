import Mathlib

/-!
# A374067: permanents of prime Toeplitz matrices with unit diagonal

Source: https://oeis.org/A374067
Credit: @jarrettbranch

A374067: `a(n)` is the permanent of the symmetric Toeplitz matrix of order `n` whose element
`(i,j)` equals the `|i-j|`-th prime, or `1` if `i = j`: `1, 1, 5, 42, 753, ...`. The entry records:
*Conjecture: a(n) is the minimal permanent of an n X n symmetric Toeplitz matrix having 1 on the
main diagonal and all the first n-1 primes off-diagonal. - Stefano Spezia, Jul 08 2024*

Conventions:
* A symmetric Toeplitz matrix is determined by its first row `(c_0, c_1, ..., c_(n-1))`, with
  entry `c_|i-j|` at `(i, j)`. Here `c_0 = 1`, and "all the first `n-1` primes off-diagonal" means
  that `(c_1, ..., c_(n-1))` is an arrangement of the first `n-1` primes, given by a permutation
  `σ` of `Fin (n-1)`: `c_d = prime(σ(d-1) + 1) = Nat.nth Nat.Prime (σ (d-1))`. A374067 itself is
  the case `σ = id`.
* `main` is stated for matrices of order `n + 1` (with `σ` a permutation of `Fin n`), which covers
  every order `≥ 1`. (Order 0 is trivial.)
-/

namespace OMA.S_oeis_a374067

/-- The symmetric Toeplitz matrix of order `n + 1` with `1` on the diagonal and the primes
arranged by `σ` off the diagonal. -/
noncomputable def toeplitz (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  fun i j =>
    let d := Int.natAbs ((i : ℤ) - (j : ℤ))
    if i = j then 1 else if h : d - 1 < n then Nat.nth Nat.Prime (σ ⟨d - 1, h⟩) else 0

/-- Spezia's conjecture (OEIS A374067): the primes in increasing order minimize the permanent. -/
theorem main : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent := by
  sorry

end OMA.S_oeis_a374067
