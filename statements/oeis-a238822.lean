import Mathlib

/-!
# OEIS A238822: equilateral triangles in the regular 3n-gon with all diagonals, odd n

Source: https://oeis.org/A238822
`a(n)` is the number of equilateral triangles bounded by the sides and diagonals of a regular
`3n`-gon, offset 1, terms 1, 14, 69, 188, 465, 882, 1645, ...
Conjecture (Vilim Lendvaj, Jul 24 2024): for odd `n`, `a(n) = n*(n+1)^3/2 - 3*n^2`.

Conventions. The `3n`-gon has vertices `V_k = (cos(2πk/(3n)), sin(2πk/(3n)))`, `0 ≤ k < 3n`
(the count does not depend on position or size); its sides and diagonals are the segments
`[V_i, V_j]`, `i ≠ j`. A triangle bounded by them is a set of three distinct points `{A, B, C}`
such that each side `[A, B]`, `[B, C]`, `[C, A]` lies inside one side or diagonal; it is
equilateral when the three squared side lengths are equal. Triangles are counted as point sets,
so each is counted once. This reading reproduces the listed `a(1..6) = 1, 14, 69, 188, 465, 882`
(an independent floating-point count, which also covers the even `n`). The formula is stated in
`ℚ` for every odd `n` (then `n ≥ 1`).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a238822

/-- The `k`-th vertex of the regular `3n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * k / (3 * n)), Real.sin (2 * Real.pi * k / (3 * n)))

/-- The segment `[A, B]` lies inside a side or a diagonal of the regular `3n`-gon. -/
def OnSideOrDiagonal (n : ℕ) (A B : ℝ × ℝ) : Prop :=
  ∃ i j : ℕ, i < 3 * n ∧ j < 3 * n ∧ i ≠ j ∧
    segment ℝ A B ⊆ segment ℝ (vertex n i) (vertex n j)

/-- The squared Euclidean distance in the plane. -/
def sqDist (P Q : ℝ × ℝ) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- `T` is an equilateral triangle bounded by the sides and diagonals of the `3n`-gon. -/
def IsEquilateralTriangle (n : ℕ) (T : Finset (ℝ × ℝ)) : Prop :=
  ∃ A B C : ℝ × ℝ, T = {A, B, C} ∧ A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
    sqDist A B = sqDist B C ∧ sqDist B C = sqDist C A ∧
    OnSideOrDiagonal n A B ∧ OnSideOrDiagonal n B C ∧ OnSideOrDiagonal n C A

/-- A238822. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {T : Finset (ℝ × ℝ) | IsEquilateralTriangle n T}

theorem main :
    ∀ n : ℕ, Odd n → (a n : ℚ) = n * (n + 1) ^ 3 / 2 - 3 * n ^ 2 := by
  sorry

end OMA.S_oeis_a238822
