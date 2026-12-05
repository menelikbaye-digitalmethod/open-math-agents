import Mathlib

/-!
# A331377: The areas of the triangles formed by joining three consecutive primes as vertices on the Ulam spiral.

Source: https://oeis.org/A331377
Credit: @sobrien032

Board text (as displayed):

> Assuming the truth of the Legendre conjecture one can show all areas will be integer values. Consider that the area, A, of a triangle is given by half the magnitude of the cross product of the vectors from the second prime of the triple to the first and third primes, i.e., A = |x1*y2 - y1*x2|/2. Any two primes on the same vertical or horizontal line of the spiral will always be a multiple of two units apart, so either x1 = 2*k, y1 = 0, or x1 = 0, y1 = 2*k where k is an integer with |k| >= 0. Assuming the third prime is not on the same line then A will be an even number divided by 2, which is always an integer. The only possibility for A being a non-integer is for all three primes to lie on three different vertical and/or horizontal spiral lines. Note that only the lower-right corner of the spiral has an even number. Therefore if we start on any right vertical line moving counterclockwise

The opening sentence gives the claim. The conclusion of the full comment in OEIS revision 27
restates the implication from Legendre's conjecture to integer area for every consecutive-prime
triangle. The intervening geometric observations are the entry's proposed argument.

The offset is 1 (the first field of `%O 1,2`). Its second field records that the second listed
term is the first of magnitude greater than 1. `prime n` is A000040(n), with `prime 1 = 2`.
The Ulam spiral labels 1 at (0, 0), takes its first step east, and turns counterclockwise
through east, north, west, south along runs of lengths 1, 1, 2, 2, 3, 3, and so on.
This gives the entry's coordinates (1, 0), (1, 1), and (−1, 1) for 2, 3, and 5 respectively.
The vertices for index `n ≥ 1` are the labels `prime n`, `prime (n+1)`, and `prime (n+2)`.
The area is the absolute determinant divided by 2 in ℚ, including zero for collinear vertices.
Integer area means that the rational area equals an integer cast to ℚ.

Legendre's conjecture means that for every integer `m ≥ 1` there is a prime strictly between
`m²` and `(m+1)²`. The other suggestion in the entry concerns whether every nonnegative integer
occurs as an area. The board's claim concerns integrality of the areas that occur.
-/

namespace OMA.S_oeis_a331377

/-- The `n`-th prime, indexed from `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The direction of the given zero-based run of the spiral. -/
def direction (run : ℕ) : ℤ × ℤ :=
  match run % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- After `steps` steps, the current run and the steps left in it after the next step.
Run `r` has length `r / 2 + 1`. A zero countdown ends the run on the next step. -/
def runState : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | steps + 1 =>
      let (run, remaining) := runState steps
      if remaining = 0 then (run + 1, (run + 1) / 2) else (run, remaining - 1)

/-- The grid point reached after taking the given number of unit steps from the origin. -/
def walk : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | steps + 1 => walk steps + direction (runState steps).1

/-- The coordinates of a positive label of the Ulam spiral. -/
def spiral (label : ℕ) : ℤ × ℤ := walk (label - 1)

/-- The area from the two vectors based at the middle vertex. -/
def triangleArea (v w : ℤ × ℤ) : ℚ :=
  (↑(|v.1 * w.2 - v.2 * w.1|) : ℚ) / 2

/-- A331377 at index `n`, with `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℚ :=
  let middle := spiral (prime (n + 1))
  triangleArea (spiral (prime n) - middle) (spiral (prime (n + 2)) - middle)

/-- Legendre's conjecture with strict inequalities between consecutive squares. -/
def Legendre : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem main : Legendre → ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, a n = (z : ℚ) := by
  sorry

end OMA.S_oeis_a331377
