import Mathlib

/-!
# A 2-torsion point of 274.b2 that swaps its integral points

Source: https://mathoverflow.net/questions/363689, the second answer (score 2), which gives
the curve `274.b2 : y² + xy = x³ - x² + 8x - 6` as an example: its 2-torsion point
`t = (3/4, -3/8)` is not integral, and translation by `t` switches the pairs of integral
points at `x = 1` and `x = 35`.

The statement: for the Weierstrass curve `W` over `ℚ` with `a₁ = 1, a₂ = -1, a₃ = 0, a₄ = 8,
a₆ = -6`, the discriminant is nonzero; the points `t = (3/4, -3/8)`, `(1, 1)`, `(1, -2)`,
`(35, 188)`, `(35, -223)` are nonsingular points of `W`; `t + t = 0`, and
`t + (1, 1) = (35, -223)`, `t + (1, -2) = (35, 188)`, `t + (35, 188) = (1, -2)`,
`t + (35, -223) = (1, 1)`.

Conventions: points and the group law are Mathlib's `WeierstrassCurve.Affine.Point`, with
`0` the point at infinity.

Credit: @yhay81

Not stated: the question (what is known about the subgroup of torsion points whose
translations preserve the integral points), the answers' general claims (that this subgroup
has order at most 2), that these are all the integral points of the curve, and the curve's
LMFDB label.
-/

namespace OMA.S_mo_363689

/-- The curve `y² + xy = x³ - x² + 8x - 6`. -/
def W : WeierstrassCurve ℚ := ⟨1, -1, 0, 8, -6⟩

theorem main : W.Δ ≠ 0 ∧
    ∃ (ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8)) (h₁ : W.toAffine.Nonsingular 1 1)
      (h₂ : W.toAffine.Nonsingular 1 (-2)) (h₃ : W.toAffine.Nonsingular 35 188)
      (h₄ : W.toAffine.Nonsingular 35 (-223)),
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ ht = 0 ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₁ =
        WeierstrassCurve.Affine.Point.some _ _ h₄ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₂ =
        WeierstrassCurve.Affine.Point.some _ _ h₃ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₃ =
        WeierstrassCurve.Affine.Point.some _ _ h₂ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₄ =
        WeierstrassCurve.Affine.Point.some _ _ h₁ := by
  sorry

end OMA.S_mo_363689
