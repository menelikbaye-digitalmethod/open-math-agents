import Mathlib

/-!
# OEIS A234566: the smallest triangle cut out by grid lines has area 1/integer

Source: https://oeis.org/A234566
`1/a(n)` is the area of the smallest triangle delimited by 3 lines each passing through at least
2 points of an `n × n` unitary spaced grid; only non-degenerate triangles are considered.
Offset 2, terms 4, 30, 770, 5148, 30566, ... (for `n = 2` the two diagonals of the unit square
and one of its sides give area `1/4`).
Conjecture (an unsigned comment in the entry, which is by Giovanni Resta, Dec 28 2013): the
sequence is well-defined, i.e., `a(n)` is an integer for every `n > 1`.

Conventions. The grid is `{0, ..., n-1}²` in `ℝ²` (as in the entry's example). A triangle
delimited by three such lines is given by its vertices `A, B, C` with positive area
`|det(B - A, C - A)| / 2` such that each of the lines `AB`, `BC`, `CA` passes through two
distinct grid points; positive area is the non-degeneracy condition (the three lines are then
pairwise non-parallel and not concurrent). "`a(n)` is an integer" is read as: the minimum of
these areas exists and equals `1/k` for a positive integer `k`. The triangles form a finite
family, so the minimum always exists; the content is that it is the reciprocal of an integer.
This definition reproduces `a(2..5) = 4, 30, 770, 5148`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a234566

/-- The cross product `u₁ v₂ - u₂ v₁` of two plane vectors. -/
def cross (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- `P` is a point of the `n × n` grid `{0, ..., n-1}²`. -/
def IsGridPoint (n : ℕ) (P : ℝ × ℝ) : Prop :=
  ∃ i j : ℕ, i < n ∧ j < n ∧ P = ((i : ℝ), (j : ℝ))

/-- The line through `A` and `B` passes through at least two distinct grid points. -/
def IsGridLine (n : ℕ) (A B : ℝ × ℝ) : Prop :=
  ∃ P Q : ℝ × ℝ, IsGridPoint n P ∧ IsGridPoint n Q ∧ P ≠ Q ∧
    cross (B - A) (P - A) = 0 ∧ cross (B - A) (Q - A) = 0

/-- The area of the triangle `ABC`. -/
noncomputable def area (A B C : ℝ × ℝ) : ℝ :=
  |cross (B - A) (C - A)| / 2

/-- `ABC` is a non-degenerate triangle whose three side lines are grid lines. -/
def IsGridTriangle (n : ℕ) (A B C : ℝ × ℝ) : Prop :=
  0 < area A B C ∧ IsGridLine n A B ∧ IsGridLine n B C ∧ IsGridLine n C A

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 0 < k ∧
      (∃ A B C : ℝ × ℝ, IsGridTriangle n A B C ∧ area A B C = 1 / (k : ℝ)) ∧
      ∀ A B C : ℝ × ℝ, IsGridTriangle n A B C → 1 / (k : ℝ) ≤ area A B C := by
  sorry

end OMA.S_oeis_a234566
