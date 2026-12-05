import Mathlib

/-!
# OEIS A383595: squares with prime vertices in Ulam's spiral

Source: https://oeis.org/A383595
Credit: Sudharsan Rajendiran

In Ulam's spiral the positive integers `1, 2, 3, ...` are written along a square spiral starting at
the origin. A383595(n) concerns squares whose sides are parallel to the rows and columns of the
spiral, whose four vertices carry prime numbers, and one of whose vertices carries `prime(n)`. The
entry conjectures: if a prime is a vertex of a square of prime vertices, then it is a vertex of
infinitely many squares whose vertices are prime. This is what we state (it does not depend on how
A383595 picks `k` among the vertices).

Conventions: the number `m ≥ 1` sits in cell `pos (m - 1) : ℤ × ℤ`, where the spiral starts at the
origin and its run `r` has length `r / 2 + 1` in direction east, north, west, south for
`r % 4 = 0, 1, 2, 3` (the orientation of the spiral does not affect which cell sets are axis-parallel
squares). A square is given by its lower-left corner `(x, y)` and its side `s ≥ 1`; its vertices are
`(x, y)`, `(x + s, y)`, `(x, y + s)`, `(x + s, y + s)`.
-/

namespace OMA.S_oeis_a383595

/-- The direction of the `r`-th run of the spiral: east, north, west, south, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, 1) else if r % 4 = 2 then (-1, 0) else (0, -1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the number `k + 1` in Ulam's spiral. -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- The four vertices of the axis-parallel square with lower-left corner `(x, y)` and side `s`. -/
def corners (q : ℤ × ℤ × ℕ) : List (ℤ × ℤ) :=
  [(q.1, q.2.1), (q.1 + (q.2.2 : ℤ), q.2.1), (q.1, q.2.1 + (q.2.2 : ℤ)),
    (q.1 + (q.2.2 : ℤ), q.2.1 + (q.2.2 : ℤ))]

/-- `q` is a square of side at least 1 all of whose vertices carry primes, one of them being `p`. -/
def Good (p : ℕ) (q : ℤ × ℤ × ℕ) : Prop :=
  1 ≤ q.2.2 ∧ pos (p - 1) ∈ corners q ∧
    ∀ c ∈ corners q, ∃ m : ℕ, m.Prime ∧ pos (m - 1) = c

/-- A prime that is a vertex of one square with prime vertices is a vertex of infinitely many. -/
theorem main : ∀ p : ℕ, p.Prime → (∃ q, Good p q) → Set.Infinite {q : ℤ × ℤ × ℕ | Good p q} := by
  sorry

end OMA.S_oeis_a383595
