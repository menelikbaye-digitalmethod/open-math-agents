import Mathlib

/-!
# Continuous map from C^4 to R that changes sign under circular permutation of coordinates and
that is 0 only for squares

Source: https://mathoverflow.net/questions/357697
Credit: @xor2k

The question (MathOverflow 357697) reads:
  Does there exist a continuous map f from C^4 to R such that:
  i) there exists four distinct complex numbers a, b, c, d, s.t. f(a,b,c,d)f(b,c,d,a)<0
  ii) for every (x,y,z,t) in C^4, f(x,y,z,t)=0 implies that x, y, z, t are the corners of a
  square in the complex plane?

What is stated: the existence of such an f, exactly as asked. The remark of the post on the
inscribed square problem is motivation and is not stated.

Conventions:
* C^4 is `ℂ × ℂ × ℂ × ℂ` with the product topology, and (x,y,z,t) is `(x, y, z, t)`.
* x, y, z, t are the corners of a square (`IsSquareQuad`): the set {x, y, z, t} equals the
  set of corners {w + v, w + i v, w - v, w - i v} of the square with center w and one
  half-diagonal v. The order of x, y, z, t along the square is not prescribed, and the
  degenerate square v = 0 (all four points equal) is admitted. Both choices make condition ii)
  weaker, hence the existence claim weaker than under the readings with corners in cyclic order
  or with a nondegenerate square; a negative answer here is a negative answer for those readings.
-/

namespace OMA.S_mo_357697

open Complex

/-- The four complex numbers `x.1, x.2.1, x.2.2.1, x.2.2.2` are the corners of a square
`{w + v, w + i v, w - v, w - i v}` (in any order; `v = 0` admitted). -/
def IsSquareQuad (x : ℂ × ℂ × ℂ × ℂ) : Prop :=
  ∃ w v : ℂ, ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Set ℂ) = {w + v, w + I * v, w - v, w - I * v}

/-- There is a continuous map `f : ℂ^4 → ℝ` with `f(a,b,c,d) f(b,c,d,a) < 0` for some four
distinct complex numbers `a, b, c, d`, that vanishes only at corner quadruples of squares. -/
theorem main :
    ∃ f : ℂ × ℂ × ℂ × ℂ → ℝ, Continuous f ∧
      (∃ a b c d : ℂ, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        f (a, b, c, d) * f (b, c, d, a) < 0) ∧
      ∀ x : ℂ × ℂ × ℂ × ℂ, f x = 0 → IsSquareQuad x := by
  sorry

end OMA.S_mo_357697
