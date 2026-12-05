import Mathlib

/-!
# OEIS A309573: sums of square-spiral labels on the circle of radius n

Source: https://oeis.org/A309573
Credit: Sudharsan Rajendiran

A309573(n) is the sum of the labels of the lattice points, enumerated by the square number spiral
starting with 0 at the origin, that lie on the circle `x^2 + y^2 = n^2` centered at the origin. The
entry conjectures: `a(n)` is a term of A277699 iff `a(n)/16 = A277699(n)`. Here A277699(m) is the
carryless binary product `A048720(m, A065621(m))`, where A065621(m) = `m XOR 2(m - (m AND -m))`.

Conventions: the spiral cell of label `k` is `pos k` (as in the A257340 statements): runs of moves
right, down, left, up of lengths 1, 1, 2, 2, 3, 3, ...; the circles are invariant under all
rotations and reflections of the lattice, so the orientation of the spiral does not matter. Every
lattice point with `|x|, |y| ≤ n` has a label below `(2n+1)^2`, so `a n` sums over those labels.
`m AND -m` is the lowest set bit `2 ^ m.factorization 2` for `m ≥ 1`. The carryless product `clmul x y`
XORs the shifts `x <<< i` over the set bits `i` of `y`. Since A277699 has offset 1, the conjecture is
stated for `n ≥ 1` (and `a(n)/16 = A277699(n)` is written `a n = 16 * A277699 n`; all `a(n)` are
multiples of 16). These definitions reproduce the listed data of A309573 and A277699.
-/

namespace OMA.S_oeis_a309573

/-- Direction of run `r`: right, down, left, up. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell labelled `k` in the square spiral (label 0 at the origin). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- A309573(n): the sum of the labels of the spiral cells on the circle `x^2 + y^2 = n^2`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range ((2 * n + 1) ^ 2)).filter
    (fun k => (pos k).1 ^ 2 + (pos k).2 ^ 2 = (n : ℤ) ^ 2), k

/-- A048720: carryless (GF(2)[x]) product of the binary expansions of `x` and `y`. -/
def clmul (x y : ℕ) : ℕ :=
  ((List.range (Nat.size y)).filter (fun i => y.testBit i)).foldl (fun s i => s ^^^ (x <<< i)) 0

/-- A065621(m) = `m XOR 2 (m - (m AND -m))`. -/
def A065621 (m : ℕ) : ℕ := m ^^^ (2 * (m - 2 ^ m.factorization 2))

/-- A277699(m) = A048720(m, A065621(m)). -/
def A277699 (m : ℕ) : ℕ := clmul m (A065621 m)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ m : ℕ, 1 ≤ m ∧ A277699 m = a n) ↔ a n = 16 * A277699 n) := by
  sorry

end OMA.S_oeis_a309573
