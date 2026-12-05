import Mathlib

/-!
# OEIS A316460: even numbers that are not sums of two prime-index primes

Source: https://oeis.org/A316460
Credit: Sudharsan Rajendiran

A316460 lists the even integers not of the form `prime(prime(x)) + prime(prime(y))` with
`x > y > 0` (2, 4, 6, 10, 12, 18, ...). The entry calls `prime(prime(x))` a
1-(prime-index-prime), and an m-(prime-index-prime) is a number obtained with `m` prime-on-prime
iterations, i.e. `prime(prime(...prime(x)...))` with `m + 1` applications of `prime`, `x ≥ 1`
(so a 0-(prime-index-prime) is just a prime). Andrei-Lucian Dragoi (Jul 2018) conjectures:
for any `m ≥ 0` and `n ≥ 0`, all sufficiently large even numbers are the sum of an
m-(prime-index-prime) and an n-(prime-index-prime).

Formalization conventions: `prime x = Nat.nth Nat.Prime (x - 1)` is the `x`-th prime for `x ≥ 1`
(1-indexed, `prime 1 = 2`); `IsPIP m v` says `v = prime^[m + 1] x` for some `x ≥ 1`. All inner
arguments are then at least `2`, so no junk index occurs. The two summands are not required to be
distinct (the conjecture as stated places no such condition).
-/

namespace OMA.S_oeis_a316460

/-- The `x`-th prime, 1-indexed: `prime 1 = 2`, `prime 2 = 3`, ... -/
noncomputable def prime (x : ℕ) : ℕ := Nat.nth Nat.Prime (x - 1)

/-- `v` is an `m`-(prime-index-prime): `v = prime (prime (... (prime x)))` with `m + 1`
applications of `prime`, for some `x ≥ 1`. -/
def IsPIP (m v : ℕ) : Prop := ∃ x : ℕ, 1 ≤ x ∧ v = prime^[m + 1] x

theorem main : ∀ m n : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Even k →
    ∃ u v : ℕ, IsPIP m u ∧ IsPIP n v ∧ k = u + v := by
  sorry

end OMA.S_oeis_a316460
