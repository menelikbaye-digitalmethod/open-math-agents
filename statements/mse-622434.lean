import Mathlib

/-!
# There is no perfect cuboid that is a cube

Status: known result (classical: `√2` is irrational, so a cube with integer edge `a` has the
irrational face diagonal `a √2`; one of the answers to the question, 2013, makes this point).

Source: https://math.stackexchange.com/questions/622434
Credit: @ivillar

Question (Math.SE, December 2013). Is there any proof that there is no cubic perfect cuboid?
A perfect cuboid is a box whose edges, face diagonals and body diagonal all have integer length.

The question asks about cubes, i.e. perfect cuboids with three equal edges; `main` states that
there is none. (Whether a perfect cuboid with arbitrary edges exists is the famous open
problem, which this statement does not address.)

Formalization notes:
* `IsPerfectCuboid a b c` says that the edges `a, b, c` are positive integers and that the three
  face diagonals `√(a² + b²)`, `√(a² + c²)`, `√(b² + c²)` and the body diagonal
  `√(a² + b² + c²)` are integers.
* A cube is the case `a = b = c`.
-/

namespace OMA.S_mse_622434

/-- The box with edges `a, b, c` is a perfect cuboid. -/
def IsPerfectCuboid (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ (∃ d : ℕ, d ^ 2 = a ^ 2 + b ^ 2) ∧ (∃ e : ℕ, e ^ 2 = a ^ 2 + c ^ 2) ∧
    (∃ f : ℕ, f ^ 2 = b ^ 2 + c ^ 2) ∧ (∃ g : ℕ, g ^ 2 = a ^ 2 + b ^ 2 + c ^ 2)

/-- No cube is a perfect cuboid. -/
theorem main : ∀ a : ℕ, ¬ IsPerfectCuboid a a a := by
  sorry

end OMA.S_mse_622434
