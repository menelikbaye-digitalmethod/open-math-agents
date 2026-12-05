import Mathlib

/-!
# OEIS A368748: non-prime-powers strictly between consecutive primes

Source: https://oeis.org/A368748
Credit: Sudharsan Rajendiran

A368748(n) (offset 1) is the number of integers `m` with `prime(n) < m < prime(n+1)` that are not
prime powers (all such `m` are composite). The entry (Gus Wiseman, Jan 2024) conjectures that every
nonnegative integer appears in this sequence at least once. We state: for every `k : ℕ` there is
`n ≥ 1` with `a(n) = k`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`); prime powers are
`IsPrimePow` (`p^e` with `p` prime and `e ≥ 1`, so `1` is not a prime power, though it never lies
in the counted ranges).
-/

namespace OMA.S_oeis_a368748

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A368748(n): the number of `m` with `prime(n) < m < prime(n+1)` that are not prime powers. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (prime n) (prime (n + 1))).filter fun m => ¬ IsPrimePow m).card

theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a368748
