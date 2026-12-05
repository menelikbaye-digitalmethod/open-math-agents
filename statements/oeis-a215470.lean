import Mathlib

/-!
# OEIS A215470: primes with exactly four prime neighbors in the square spiral

Source: https://oeis.org/A215470
Credit: @max-otc

Claim (Alex Ratushnyak's conjecture): the sequence is infinite, i.e. there are infinitely many primes p
such that exactly four of the eight spiral neighbors of p are prime.
Conventions: the positive integers are placed on a square spiral with 1 at the origin, 2 to its right,
then turning counterclockwise. The eight neighbors of p are the integers whose position is at Chebyshev
distance exactly 1 from the position of p. The OEIS reflection and rotation choice does not change the
neighbor sets.
-/

namespace OMA.S_oeis_a215470

/-- Direction (unit step) of the move from `n` to `n+1` on the spiral: the number of corners
`floor((t+1)^2/4)` (t ≥ 1) that are `< n`, taken mod 4, picks right, up, left, down. -/
def dir (n : ℕ) : ℤ × ℤ :=
  match ((Finset.range (2 * n)).filter (fun t => 1 ≤ t ∧ (t + 1) ^ 2 / 4 < n)).card % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- Position of the integer `n ≥ 1` on the square spiral, with `1` at the origin. -/
def pos (n : ℕ) : ℤ × ℤ :=
  ((Finset.Icc 1 (n - 1)).sum fun i => (dir i).1, (Finset.Icc 1 (n - 1)).sum fun i => (dir i).2)

/-- Number of primes among the eight spiral neighbors of `p`. -/
noncomputable def primeNbrs (p : ℕ) : ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ≠ p ∧ m.Prime ∧
    |(pos m).1 - (pos p).1| ≤ 1 ∧ |(pos m).2 - (pos p).2| ≤ 1}.ncard

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ primeNbrs p = 4} := by
  sorry

end OMA.S_oeis_a215470
