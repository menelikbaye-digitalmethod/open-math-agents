import Mathlib

/-!
# A smooth conic with a rational point at infinity has an affine rational point

Source: https://arxiv.org/abs/2608.25975, the Lemma in subsection "Problem (P1)" of section
"Equations of Degree 2" (Fabio Ferrari Ruffino, "Introduction to the Birch and Swinnerton-Dyer
Conjecture")

For integers `a, ..., f` with `(a, b, c) ≠ (0, 0, 0)`, consider the conic
`a x^2 + b x y + c y^2 + d x + e y + f = 0` (1) and its homogenization
`a x^2 + b x y + c y^2 + d x u + e y u + f u^2 = 0` (2). The paper assumes the conic
irreducible, and its footnote counts a factorization into lines with irrational coefficients
(`x^2 - 2 = 0`, `2 x^2 - 3 y^2 = 0`) as reducible, so the conic is absolutely irreducible. For a
conic this means that the symmetric matrix `[[2a, b, d], [b, 2c, e], [d, e, 2f]]` is
nonsingular, which is the hypothesis used here. (It is needed: `x^2 - 2 = 0` has the integral
point `(0, 1, 0)` of (2) and no rational point.)

The lemma: the following are equivalent: (i) (1) has a rational solution; (ii) (2) has a
non-vanishing integral solution; (iii) (2) has a non-vanishing rational solution. If these
hold, then (2) has an integral solution `(k, h, l)` with `l ≠ 0`. All of this is stated here,
with `conic` the left side of (1) on `ℚ` and `hom` the left side of (2) on any commutative
ring.

Credit: @yhay81

Not stated: the paper's parametrization of all rational points (problem (P2)), and its
results on cubics and the Birch and Swinnerton-Dyer conjecture.
-/

namespace OMA.S_arxiv_2608_25975

/-- The left side of `a x^2 + b x y + c y^2 + d x + e y + f = 0`. -/
def conic (a b c d e f : ℤ) (x y : ℚ) : ℚ :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f

/-- The left side of `a x^2 + b x y + c y^2 + d x u + e y u + f u^2 = 0`. -/
def hom {R : Type} [CommRing R] (a b c d e f : ℤ) (x y u : R) : R :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * u + e * y * u + f * u ^ 2

theorem main : ∀ a b c d e f : ℤ, (a, b, c) ≠ (0, 0, 0) →
    (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0 →
    ((∃ x y : ℚ, conic a b c d e f x y = 0) ↔
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ∧
    ((∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ↔
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ∧
    ((∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0) := by
  sorry

end OMA.S_arxiv_2608_25975
