import Mathlib

/-!
# OEIS A256448: a(n) = A250474(n+1) - A250477(n)

Source: https://oeis.org/A256448
Credit: Sudharsan Rajendiran

A256448(n) tells how many more positive integers there are `≤ prime(n+1)^2` whose smallest prime
factor is at least `prime(n+1)`, as compared to how many positive integers there are
`≤ prime(n) * prime(n+1)` whose smallest prime factor is at least `prime(n)` (offset 1, a(1) = -1).
Antti Karttunen conjectured (Conjecture 1) that `a(n) > 0` for `n ≥ 2`. (His Conjecture 2, a limit of
ratios, is asymptotic and is not stated; he also notes it is not necessarily true.)

Conventions: `prime n = Nat.nth Nat.Prime (n - 1)`, so `prime 1 = 2`. The integer 1 has no prime
factor and is not counted (this matches the entry's example a(1) = 4 - 5); with `Nat.minFac 1 = 1`
this is automatic, since the counted `k` satisfy `Nat.minFac k ≥ p ≥ 2`. The difference is taken in `ℤ`.
-/

namespace OMA.S_oeis_a256448

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The number of `k` with `1 ≤ k ≤ L` whose smallest prime factor is at least `p`
(for `p ≥ 2`, `k = 1` is excluded since `Nat.minFac 1 = 1`). -/
def cnt (L p : ℕ) : ℕ :=
  ((Finset.Icc 1 L).filter (fun k => p ≤ Nat.minFac k)).card

/-- A256448(n) = cnt(prime(n+1)^2, prime(n+1)) - cnt(prime(n) * prime(n+1), prime(n)). -/
noncomputable def a (n : ℕ) : ℤ :=
  (cnt (prime (n + 1) ^ 2) (prime (n + 1)) : ℤ) - (cnt (prime n * prime (n + 1)) (prime n) : ℤ)

/-- Conjecture 1: `a(n) > 0` for all `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a256448
