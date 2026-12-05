import Mathlib

/-!
# A229075: the constant `21` in `p^2 + q^2 + c`

Source: https://oeis.org/A229075
Credit: @trnorga

A229075 lists the primes of the form `p^2 + q^2 + 21` with `p` and `q` consecutive primes. The OEIS
entry states:

  Conjecture: the expression `p^2 + q^2 + c` with `p` and `q` consecutive primes and `c = 21`
  generates more primes than any other value of `c` in the range `1..150`.

Conventions. `count c` is the number of indices `i < 5000` such that
`Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c` is prime, i.e. `p` runs over the first
5000 primes `2, ..., 48611` and `q` is the next prime; 5000 is the range of the entry's own b-file
(Table of n, a(n) for n = 1..5000). `c` ranges over the integers `1, ..., 150` inclusive, and
`generates more primes` is stated as a strict inequality.
-/

namespace OMA.S_oeis_a229075

/-- Number of `p` among the first 5000 primes (with `q` the next prime) such that
`p^2 + q^2 + c` is prime. -/
noncomputable def count (c : ℕ) : ℕ :=
  ((Finset.range 5000).filter fun i =>
    (Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c).Prime).card

/-- Conjecture: `c = 21` yields strictly more primes than every other `c` with `1 ≤ c ≤ 150`. -/
theorem main : ∀ c : ℕ, 1 ≤ c → c ≤ 150 → c ≠ 21 → count c < count 21 := by
  sorry

end OMA.S_oeis_a229075
