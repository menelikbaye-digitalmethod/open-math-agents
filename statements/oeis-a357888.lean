import Mathlib

/-!
# OEIS A357888: smallest-area strictly convex lattice polygons

Source: https://oeis.org/A357888
Credit: Sudharsan Rajendiran

A357888(n) is the minimal squared length of the longest side of a strictly convex grid `n`-gon of
smallest area (the smallest areas are A070911). The entry states the conjecture that for `n ≥ 8`
at least one polygon of smallest area exists with 4 sides of length 1, additionally (in the same
polygon) with 4 sides of squared length 2 for `n ≥ 12`. We state: for every `n ≥ 8` there is a strictly convex lattice `n`-gon of smallest area with
exactly 4 sides of squared length 1 and, when `n ≥ 12`, also exactly 4 sides of squared length 2.
(Edges of a strictly convex polygon have pairwise distinct directions, so a polygon has at most 4
sides of squared length 1 and at most 4 of squared length 2; hence 4 sides means exactly 4.)

Conventions: an `n`-gon is an `n`-periodic map `p : ℕ → ℤ × ℤ` (vertices `p 0, ..., p (n-1)` in
counterclockwise order); it is strictly convex when every vertex other than the two endpoints of a
side lies strictly to the left of that side, i.e. `cross (p (i+1) - p i) (p j - p i) > 0`. Twice
the area is the shoelace sum `Sum_{i<n} cross (p i) (p (i+1))`. Smallest area means minimal among
all strictly convex lattice `n`-gons. A dynamic-programming search over edge vectors confirms the
minimal doubled areas `14, 21, 28, 43, 48, ...` (A070911) and the claim for `8 ≤ n ≤ 16`.
-/

namespace OMA.S_oeis_a357888

/-- The cross product (determinant) of two integer vectors. -/
def cross (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean length of an integer vector. -/
def sqLen (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2

/-- `p` is a strictly convex counterclockwise lattice `n`-gon. -/
def IsConvexGon (n : ℕ) (p : ℕ → ℤ × ℤ) : Prop :=
  3 ≤ n ∧ Function.Periodic p n ∧
    ∀ i j : ℕ, i < n → j < n → j ≠ i → j ≠ (i + 1) % n →
      0 < cross (p (i + 1) - p i) (p j - p i)

/-- Twice the area of the polygon (shoelace formula). -/
def area2 (n : ℕ) (p : ℕ → ℤ × ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, cross (p i) (p (i + 1))

/-- The number of sides of the polygon with squared length `s`. -/
def numSides (n : ℕ) (p : ℕ → ℤ × ℤ) (s : ℤ) : ℕ :=
  ((Finset.range n).filter (fun i => sqLen (p (i + 1) - p i) = s)).card

theorem main : ∀ n : ℕ, 8 ≤ n → ∃ p : ℕ → ℤ × ℤ, IsConvexGon n p ∧
    (∀ q : ℕ → ℤ × ℤ, IsConvexGon n q → area2 n p ≤ area2 n q) ∧
    numSides n p 1 = 4 ∧ (12 ≤ n → numSides n p 2 = 4) := by
  sorry

end OMA.S_oeis_a357888
