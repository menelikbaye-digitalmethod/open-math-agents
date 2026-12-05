import Mathlib

/-!
# A182134: Primes between `prime(n)` and `prime(n)^(1 + 1/n)`.

Source: https://oeis.org/A182134
Name: `a(n)` is the number of primes `p` with
`prime(n) < p < prime(n)^(1 + 1/n)`.

Conjecture (Farideh Firoozbakht): `a(n) = 1` only for
`n = 1, 2, 3, 4, 8`; equivalently the indices `n` with `a(n) = 1`
are exactly those five values.  The related open conjecture of
Firoozbakht is that `prime(n+1)^(1/(n+1)) < prime(n)^(1/n)` for
all `n >= 1`; it implies every term is positive.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The inequality `p < q^(1 + 1/n)` with `q = prime(n)` is rewritten as
`p^n < q^(n+1)`, which stays in `ℕ`.  The definition was simulated
independently and reproduces the first 500 terms of the b-file
exactly; within those 500 terms `a(n) = 1` holds precisely at
`n = 1, 2, 3, 4, 8`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a182134

/-- `nthPrime n` is the `n`-th prime (`Nat.nth` is indexed from `0`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `primeInWindow n p` says that `p` is a prime strictly between
`prime(n)` and `prime(n)^(1 + 1/n)`.  The right endpoint is expressed
as `p^n < prime(n)^(n+1)`, equivalent to `p < prime(n)^((n+1)/n)`. -/
def primeInWindow (n p : ℕ) : Prop :=
  nthPrime n < p ∧ Nat.Prime p ∧ p ^ n < nthPrime n ^ (n + 1)

/-- `a182134 n` counts the primes in the window above.  Since
`p^n < prime(n)^(n+1)` forces `p < prime(n)^(n+1)`, the finite range
below contains every admissible prime. -/
noncomputable def a182134 (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc (nthPrime n + 1) (nthPrime n ^ (n + 1))).filter
    (fun p => primeInWindow n p)).card

/-- Conjecture: the only indices `n` with exactly one prime between
`prime(n)` and `prime(n)^(1 + 1/n)` are `1, 2, 3, 4, 8`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a182134 n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8) := by
  sorry

end OMA.S_oeis_a182134
