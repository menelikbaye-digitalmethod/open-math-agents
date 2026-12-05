import Mathlib

/-!
# What are midway sections of simplices?

Source: https://mathoverflow.net/questions/378880
Credit: @zarnab222-dev

The source defines P_n as the section of the simplex in R^(n+1) with vertices
(-1,...,-1 (i times), 1,...,1 (n+1-i times)), i = 0, ..., n+1, with the midway hyperplane
x_0 + ... + x_n = 0, and asserts: P_2 is the quadrangle in R^3 with vertices (-1,0,1),
(-1,1/2,1/2), (-1/2,-1/2,1) and (0,0,0). Stated here: P_2 equals the convex hull of these four
points. Points of R^3 are functions Fin 3 -> R, the simplex is the convex hull of its four
vertices, and the section is its intersection with the plane x 0 + x 1 + x 2 = 0.
-/

namespace OMA.S_mo_378880

/-- The vertices of the simplex for n = 2: the first `i` coordinates are -1, the others 1. -/
def vert (i : Fin 4) : Fin 3 → ℝ := fun k => if (k : ℕ) < (i : ℕ) then -1 else 1

/-- The midway section P_2. -/
def P2 : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range vert) ∩ {x | x 0 + x 1 + x 2 = 0}

theorem main : P2 = convexHull ℝ
    {![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} := by
  sorry

end OMA.S_mo_378880
