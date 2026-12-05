import Mathlib

/-!
# The Hessian of a binary quartic from the minors of its catalecticant matrix

Source: https://mathoverflow.net/questions/324640

Over a field of characteristic zero, consider the binary quartic form
`f(x,y) = a x^4 + b x^3 y + c x^2 y^2 + d x y^3 + e y^4`, its catalecticant matrix
`Cat(f) = [[a, b/4, c/6], [b/4, c/6, d/4], [c/6, d/4, e]]`, the matrix `M` of minors of
`Cat(f)`, and, for a `3 x 3` matrix `M`, the binary quartic
`g_M(x,y) = sum_{i,j} M_{i,j} y^(6-i-j) x^(i+j-2)` (indices `1..3`).
The question states the following Theorem: if `M` is the matrix of minors of `Cat(f)` and
`H(x,y)` is the (suitably normalized) determinant of the Hessian matrix of `f`, then
`H(x,y) = 48 g_M(x,y)`. It writes `H` out explicitly as
`x^4 (8ac - 3b^2) - 2x^2y^2(-24ae - 3bd + 2c^2) - 4x^3y(bc - 6ad) - 4xy^3(cd - 6be) - y^4(3d^2 - 8ce)`,
and then asks for a conceptual explanation and a reference.

`main` states the Theorem, for every field `K` of characteristic zero and all
`a, b, c, d, e, x, y` in `K`, in two forms: the explicit polynomial `H` written in the question
equals `48 g_M`, and `(1/3) (f_xx f_yy - f_xy^2)` equals `48 g_M`.
A disproof would exhibit coefficients and a point where one of these identities fails.

Formalization notes:
* Normalization of `H`. The question introduces `H` as `(1/6)(f_xx f_yy - f_xy^2)`, but the
  explicit polynomial it then writes for `H` (and which it compares with `48 g_M`) equals
  `(1/3)(f_xx f_yy - f_xy^2)`: for `f = c x^2 y^2` one gets `f_xx f_yy - f_xy^2 = -12 c^2 x^2 y^2`
  while the explicit `H` is `-4 c^2 x^2 y^2`. With the factor `1/6` the Theorem would be off by
  a factor `2`. We therefore state the Theorem for the explicit `H` of the question and for the
  Hessian determinant with the factor `1/3` that this explicit `H` has.
* Minors. `minorMatrix A i j` is the determinant of `A` with row `i` and column `j` deleted
  (unsigned minors). This is the matrix `M` displayed in the question, for example
  `M_{1,1} = (8ce - 3d^2)/48` and `M_{1,2} = (12be - 2cd)/48`.
* Indices. Lean indices `i j : Fin 3` are `0`-based, so `y^(6-i-j) x^(i+j-2)` becomes
  `y^(4-i-j) x^(i+j)`; here `i + j <= 4`, so the natural subtraction is exact.
* Derivatives. `f` is the polynomial `quartic a b c d e` in `MvPolynomial (Fin 2) K` with
  `X 0 = x` and `X 1 = y`; the second partial derivatives are `MvPolynomial.pderiv`.
  The polynomial identity is stated by evaluating at every point `(x, y)` of `K`.
-/

namespace OMA.S_mo_324640

open MvPolynomial

/-- The binary quartic `a x^4 + b x^3 y + c x^2 y^2 + d x y^3 + e y^4` with `x = X 0`, `y = X 1`. -/
noncomputable def quartic {K : Type*} [Field K] (a b c d e : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 4 + C b * X 0 ^ 3 * X 1 + C c * X 0 ^ 2 * X 1 ^ 2 + C d * X 0 * X 1 ^ 3 +
    C e * X 1 ^ 4

/-- The determinant `f_xx f_yy - f_xy^2` of the Hessian matrix of `f`. -/
noncomputable def hessDet {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2

/-- The explicit polynomial `H(x,y)` written in the question. -/
def explicitH {K : Type*} [Field K] (a b c d e x y : K) : K :=
  x ^ 4 * (8 * a * c - 3 * b ^ 2) - 2 * x ^ 2 * y ^ 2 * (-24 * a * e - 3 * b * d + 2 * c ^ 2)
    - 4 * x ^ 3 * y * (b * c - 6 * a * d) - 4 * x * y ^ 3 * (c * d - 6 * b * e)
    - y ^ 4 * (3 * d ^ 2 - 8 * c * e)

/-- The catalecticant matrix of the quartic. -/
def cat {K : Type*} [Field K] (a b c d e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, b / 4, c / 6; b / 4, c / 6, d / 4; c / 6, d / 4, e]

/-- The matrix of (unsigned) `2 x 2` minors of a `3 x 3` matrix. -/
def minorMatrix {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (A.submatrix i.succAbove j.succAbove).det

/-- The binary quartic `g_M(x,y)` attached to a `3 x 3` matrix `M`. -/
def gM {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (x y : K) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * y ^ (4 - (i : ℕ) - (j : ℕ)) * x ^ ((i : ℕ) + (j : ℕ))

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a b c d e x y : K),
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y ∧
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      48 * gM (minorMatrix (cat a b c d e)) x y := by
  sorry

end OMA.S_mo_324640
