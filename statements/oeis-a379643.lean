import Mathlib

/-!
# A379643: x coordinates of the primes in a Cartesian grid walk

Source: https://oeis.org/A379643
Credit: @PastaPastaPasta

The first prime `2` is placed at the origin `(0,0)` and the second prime `3` at `(1,0)`. For the
`n`-th prime `prime(n)`, `n ≥ 3`, take a unit step from the position of `prime(n-1)` in the
direction `(prime(n) - 3) * 45` degrees counterclockwise from the positive x-axis.

Conjecture (stated in A379643): no prime appears on the negative y-axis.

Formalization notes:
* For an odd prime `q`, the angle `(q - 3) * 45°` modulo `360°` only depends on `q % 8`:
  it is `0°` for `q ≡ 3`, `90°` for `q ≡ 5`, `180°` for `q ≡ 7` and `270°` for `q ≡ 1`
  (mod 8). `step q` is the corresponding unit vector in `ℤ × ℤ`.
* The step `(1,0)` of the prime `3` moves `2` from the origin to `(1,0)`, so the position of a
  prime `p` is the sum of `step q` over the primes `3 ≤ q ≤ p` (and `(0,0)` for `p = 2`).
* "On the negative y-axis" means x coordinate `0` and y coordinate `< 0`.
-/

namespace OMA.S_oeis_a379643

/-- The unit step `(cos θ, sin θ)` with `θ = (q - 3) * 45°`, for an odd prime `q`. -/
def step (q : ℕ) : ℤ × ℤ :=
  if q % 8 = 3 then (1, 0)
  else if q % 8 = 5 then (0, 1)
  else if q % 8 = 7 then (-1, 0)
  else if q % 8 = 1 then (0, -1)
  else (0, 0)

/-- The position in the grid of the prime `p`: `2` sits at the origin, and every prime
`3 ≤ q ≤ p` contributes its unit step. -/
def position (p : ℕ) : ℤ × ℤ :=
  ∑ q ∈ (Finset.Icc 3 p).filter Nat.Prime, step q

/-- The A379643 conjecture: no prime lies on the negative y-axis. -/
theorem main : ∀ p : ℕ, p.Prime → ¬ ((position p).1 = 0 ∧ (position p).2 < 0) := by
  sorry

end OMA.S_oeis_a379643
