import Mathlib

/-!
# Degree of a regular semisimple conjugacy class in SO(3)

Source: https://mathoverflow.net/questions/404079
Credit: @t1c1

The asker asks for the degree of the conjugacy class `Cl(g)` of a regular semisimple element `g`
of a classical group `G` inside the affine space of matrices (for `SL n` it is `n!`). A comment
guesses that for a simple `G` the degree of a generic `Cl(g)` is the order of the Weyl group,
which is 2 for `SO(3)`. A variety of degree `d` meets an affine subspace of complementary
dimension in at most `d` points when the intersection is finite, and `Cl(g)` has dimension 2 in
`SO(3)`. `main` states this consequence of the guess for `G = SO(3, ℂ)`: some regular semisimple
class meets every affine subspace of codimension 2 that it meets finitely in at most 2 points.
Every regular semisimple element of `SO(3, ℂ)` (eigenvalues `1, c + s i, c - s i` distinct) is
conjugate to `rot c s` with `c ^ 2 + s ^ 2 = 1` and `s ≠ 0`. An affine subspace of codimension 2
is the solution set of `f1 X = a`, `f2 X = b` for linearly independent linear forms `f1`, `f2`.
-/

namespace OMA.S_mo_404079

/-- The special orthogonal group `SO(3, ℂ)` as a set of `3 × 3` complex matrices. -/
def SO3 : Set (Matrix (Fin 3) (Fin 3) ℂ) := {h | h.transpose * h = 1 ∧ h.det = 1}

/-- The rotation about the third coordinate axis with cosine `c` and sine `s`. -/
def rot (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![c, -s, 0; s, c, 0; 0, 0, 1]

/-- The conjugacy class of `g` in `SO(3, ℂ)`. -/
def cl (g : Matrix (Fin 3) (Fin 3) ℂ) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {X | ∃ h ∈ SO3, X = h * g * h⁻¹}

theorem main : ∃ c s : ℂ, c ^ 2 + s ^ 2 = 1 ∧ s ≠ 0 ∧
    ∀ (f1 f2 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ) (a b : ℂ), LinearIndependent ℂ ![f1, f2] →
      (cl (rot c s) ∩ {X | f1 X = a ∧ f2 X = b}).Finite →
      (cl (rot c s) ∩ {X | f1 X = a ∧ f2 X = b}).ncard ≤ 2 := by
  sorry

end OMA.S_mo_404079
