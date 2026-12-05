import Mathlib

/-!
# OEIS A368690: trajectories of x -> A368241(x) reach 2

Source: https://oeis.org/A368690
Credit: Sudharsan Rajendiran

A368241(x) is `x - prevprime(x)` if `x` is prime, `x + π(x)` otherwise, with `A368241(2) = 2`.
A368690(n) (offset 4; data 5, 2, 4, 2, 8, 3, 9, ...) is the number of terms in the trajectory from
`n` to 2 under this map, or -1 if `n` never reaches 2. The entry conjectures that every starting
`n` reaches 2 eventually.

Conventions: `prevPrime x` is the largest prime `< x` (for prime `x ≥ 3`); the conjecture is stated
for the offset range `n ≥ 4` as: some iterate of the map equals 2. (Starting points 1 and 3 are
excluded by the offset; 1 is a fixed point of the map.)
-/

namespace OMA.S_oeis_a368690

/-- The largest prime strictly below `x` (0 if there is none). -/
def prevPrime (x : ℕ) : ℕ := Nat.findGreatest Nat.Prime (x - 1)

/-- A368241: `x - prevprime(x)` for prime `x`, `x + π(x)` otherwise, and 2 at `x = 2`. -/
def g (x : ℕ) : ℕ :=
  if x = 2 then 2 else if x.Prime then x - prevPrime x else x + Nat.primeCounting x

theorem main : ∀ n : ℕ, 4 ≤ n → ∃ i : ℕ, g^[i] n = 2 := by
  sorry

end OMA.S_oeis_a368690
