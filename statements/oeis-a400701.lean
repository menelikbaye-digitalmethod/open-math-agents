import Mathlib

/-!
# OEIS A400701: growth of five collinear points in the hexagonal lattice

Source: https://oeis.org/A400701
Credit: Sudharsan Rajendiran

A400701(n) is the number of points after n iterations when one starts with five adjacent collinear
points of the hexagonal (triangular) lattice and, at every iteration, adds all lattice points that are
adjacent to at least two points already in the set. The entry conjectures that for n > 1,
`A400701(n) = A374338(n) + 4n + 7`, where A374338(n) is the number of vertices after n iterations of
the following circle construction: start with two vertices at distance 1; at every iteration draw the
circle of radius 1 around every vertex and add all intersection points of these circles as vertices.

Conventions: the hexagonal lattice is modelled as `ℤ × ℤ`, the pair `(i, j)` standing for the point
`i + j ω` with `ω = exp(iπ/3)`, so the six neighbours of `p` are `p + d` for
`d ∈ {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}`; the initial five points are `(0,0), ..., (4,0)`.
The circle construction of A374338 is stated in the plane `ℂ` with the initial vertices `0` and `1`
(so the radius is 1); an intersection point of two circles is a point at distance 1 from two distinct
vertices (tangency points included). Both counts are `Set.ncard` of the set after n iterations.
-/

namespace OMA.S_oeis_a400701

/-- Adjacency in the hexagonal (triangular) lattice `ℤ × ℤ`. -/
def Adj (p q : ℤ × ℤ) : Prop :=
  q - p ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The lattice point set after n iterations, starting from five adjacent collinear points. -/
def W : ℕ → Set (ℤ × ℤ)
  | 0 => {p | p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 4}
  | k + 1 => W k ∪ {p | ∃ q₁ ∈ W k, ∃ q₂ ∈ W k, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂}

/-- A400701(n): the number of points after n iterations. -/
noncomputable def a (n : ℕ) : ℕ := (W n).ncard

/-- The vertex set of the A374338 circle construction after n iterations. -/
def V : ℕ → Set ℂ
  | 0 => {0, 1}
  | k + 1 => V k ∪ {p | ∃ c₁ ∈ V k, ∃ c₂ ∈ V k, c₁ ≠ c₂ ∧ dist p c₁ = 1 ∧ dist p c₂ = 1}

/-- A374338(n): the number of vertices after n iterations of the circle construction. -/
noncomputable def b (n : ℕ) : ℕ := (V n).ncard

theorem main : ∀ n : ℕ, 2 ≤ n → a n = b n + 4 * n + 7 := by sorry

end OMA.S_oeis_a400701
