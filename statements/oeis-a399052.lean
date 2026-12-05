import Mathlib

/-!
# OEIS A399052: least even c such that prime(n)#/2 + c is prime

Source: https://oeis.org/A399052
Credit: Sudharsan Rajendiran

A399052(n), for `n ≥ 1`, is the least even number `c` such that `prime(n)#/2 + c` is prime, where
`prime(n)#/2` is the product of the odd primes up to `prime(n)` (the data `2, 2, 2, 2, 8, ...` show
that `c` is positive: for `n = 2`, `3 + 0` is prime but `a(2) = 2`). By analogy with Fortune's
conjecture, the entry conjectures that `a(n) < prime(n)^2` for all `n ≥ 1`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`), and `prime(n)#` is
Mathlib's `primorial`. Since `a(n)` is the least admissible `c`, the conjecture `a(n) < prime(n)^2`
is equivalent to the existence of an admissible `c < prime(n)^2`; we state it in that form,
alongside the definition of `a`.
-/

namespace OMA.S_oeis_a399052

/-- The `n`-th prime, `n ≥ 1`: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The product of the odd primes up to `prime n`, i.e. `prime(n)# / 2`. -/
noncomputable def oddPrimorial (n : ℕ) : ℕ := primorial (prime n) / 2

/-- `c` is admissible for `n`: a positive even number with `prime(n)#/2 + c` prime. -/
def Admissible (n c : ℕ) : Prop := 0 < c ∧ Even c ∧ (oddPrimorial n + c).Prime

/-- A399052(n): the least admissible `c`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {c | Admissible n c}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ c, Admissible n c ∧ c < prime n ^ 2 := by
  sorry

end OMA.S_oeis_a399052
