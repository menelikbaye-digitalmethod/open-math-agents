import Mathlib

/-!
# Adding a 2-torsion point on the elliptic curve `y^2 = x^3 + 1`

The question states that for a point `(a, b)` of `y^2 = x^3 + 1` over the complex numbers and a third
root of unity `λ` (so that `(-λ, 0)` is a non-trivial 2-torsion point), one can directly check that
`(a, b) ⊕ (-λ, 0) = ((b / (a + λ))^2 - a + λ, -3 λ^2 b / (a + λ)^2)`.

This formalizes that stated addition formula in the following honest, algebraic form: for complex
`a b λ` with `b^2 = a^3 + 1`, `λ^3 = 1` and `a + λ ≠ 0`, the displayed point `(x, y)` lies on the curve
`y^2 = x^3 + 1`, and it is the third intersection of the curve with the chord through `(a, b)` and
`(-λ, 0)`, i.e. the point `(x, -y)` lies on the line through `(-λ, 0)` of slope `b / (a + λ)`
(`-y = b / (a + λ) * (x + λ)`, stated without division as `y * (a + λ) = -b * (x + λ)`).
The group-law structure (Mathlib `WeierstrassCurve.Affine.Point`), the distinctness of the four
`y`-coordinates and the conformal-equivalence observation of the question are NOT formalized.

Source: https://mathoverflow.net/questions/412473

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_412473

theorem main : ∀ a b l : ℂ, b ^ 2 = a ^ 3 + 1 → l ^ 3 = 1 → a + l ≠ 0 →
    (let x : ℂ := (b / (a + l)) ^ 2 - a + l
     let y : ℂ := -3 * l ^ 2 * b / (a + l) ^ 2
     y ^ 2 = x ^ 3 + 1 ∧ y * (a + l) = -b * (x + l)) := by sorry

end OMA.S_mo_412473
