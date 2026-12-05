import Mathlib

/-!
# Local-to-global principle for equivalence of binary quadratic forms

Source: https://mathoverflow.net/questions/272570 (Stanley Yao Xiao, 19 June 2017)
Credit: @sobrien032

Question (MathOverflow 272570, Stanley Yao Xiao, 19 June 2017):
"Define the twisted action of GL_2(R) on f by
f_T(x, y) = (1 / det T) * f(t_1 x + t_2 y, t_3 x + t_4 y)
with T = ((t_1, t_2), (t_3, t_4)). ...
What about GL_2(Z)-equivalence? Suppose we know that f, g ∈ Z[x, y] and Δ(f) = Δ(g) not a square,
and for each prime p, there exists T_p ∈ GL_2(Z_p) such that f_{T_p} = g. Does it follow that f, g
are GL_2(Z)-equivalent?"

`main` states the affirmative answer.

Conventions:
* `BinaryQuadraticForm` represents an integral binary quadratic form
  `a * x ^ 2 + b * x * y + c * y ^ 2` (written `f_2 x^2 + f_1 xy + f_0 y^2` in the question),
  with discriminant `BinaryQuadraticForm.disc f = b ^ 2 - 4 * a * c`.
* `¬ IsSquare f.disc` states that `Δ(f)` is not a square in `ℤ` (equivalently in `ℚ`), which
  for an integral binary quadratic form is equivalent to irreducibility over `ℚ` (not factoring
  into two linear forms over `ℚ`, as clarified by the asker in the question comments) and together
  with `f.disc = g.disc` also implies twisted `GL_2(ℚ)`- and `GL_2(ℝ)`-equivalence.
* For a commutative ring `R`, `GL_2(R)` is `Matrix.GeneralLinearGroup (Fin 2) R`, whose
  determinant `T.det` lies in `Rˣ`; its inverse in `Rˣ` gives `1 / det T` without junk values.
* `f.TwistedEquiv R g` asserts the existence of `T ∈ GL_2(R)` such that
  `f.twistedEval T x y = g.eval x y` for all `x, y : R`. Over any commutative ring `R`, evaluating
  a binary quadratic form at `(1, 0)`, `(0, 1)`, and `(1, 1)` recovers all three coefficients,
  so pointwise equality is equivalent to equality of polynomials `f_T = g` in `R[x, y]`.
* Local equivalence at each prime `p` uses Mathlib's `p`-adic integers `ℤ_[p]` (`PadicInt p`).
* The introductory remark about `GL_2(ℚ)`-equivalence is background context and is not stated.
-/

namespace OMA.S_mo_272570

/-- An integral binary quadratic form `a * x ^ 2 + b * x * y + c * y ^ 2`. -/
structure BinaryQuadraticForm where
  a : ℤ
  b : ℤ
  c : ℤ

/-- The discriminant `Δ(f) = b ^ 2 - 4 * a * c` of an integral binary quadratic form. -/
def BinaryQuadraticForm.disc (f : BinaryQuadraticForm) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- Evaluation of an integral binary quadratic form over a commutative ring `R`. -/
def BinaryQuadraticForm.eval {R : Type*} [CommRing R] (f : BinaryQuadraticForm) (x y : R) : R :=
  (f.a : R) * x ^ 2 + (f.b : R) * x * y + (f.c : R) * y ^ 2

/-- The twisted action `f_T(x, y) = (det T)⁻¹ * f(t₁ x + t₂ y, t₃ x + t₄ y)` of
`T ∈ GL₂(R)` on an integral binary quadratic form `f`. -/
def BinaryQuadraticForm.twistedEval {R : Type*} [CommRing R] (f : BinaryQuadraticForm)
    (T : Matrix.GeneralLinearGroup (Fin 2) R) (x y : R) : R :=
  ((T.det⁻¹ : Rˣ) : R) *
    f.eval (T.val 0 0 * x + T.val 0 1 * y) (T.val 1 0 * x + T.val 1 1 * y)

/-- Two integral binary quadratic forms `f` and `g` are `GL₂(R)`-equivalent under the
twisted action if there exists `T ∈ GL₂(R)` such that `f_T = g`. -/
def BinaryQuadraticForm.TwistedEquiv (R : Type*) [CommRing R]
    (f g : BinaryQuadraticForm) : Prop :=
  ∃ T : Matrix.GeneralLinearGroup (Fin 2) R, ∀ x y : R, f.twistedEval T x y = g.eval x y

/-- Does the local-to-global principle hold for twisted `GL₂(ℤ)`-equivalence of integral binary
quadratic forms with equal non-square discriminant? -/
theorem main :
    ∀ f g : BinaryQuadraticForm,
      f.disc = g.disc →
      ¬ IsSquare f.disc →
      (∀ (p : ℕ) [Fact p.Prime], f.TwistedEquiv ℤ_[p] g) →
      f.TwistedEquiv ℤ g := by
  sorry

end OMA.S_mo_272570
