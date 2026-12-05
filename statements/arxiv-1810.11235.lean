import Mathlib

/-!
# Real isolated nodes of quartic spectrahedra of type D

Source: https://arxiv.org/abs/1810.11235
Authors: Martin Helsø and Kristian Ranestad
Credit: @marcusbuffett

Conjecture 1.8 in the normal-form coordinates of §3.4, equation (3.3).
The source's generic type-D pencils are represented up to projective coordinate
change and matrix congruence. Real projective changes preserve the numbers of
real isolated nodes. The closure in the coefficient chart expresses the
degeneration alternative of Conjecture 1.8.

With x₀ = 1, write (u,t,v) = (x₁,x₂,x₃). Positive definiteness in (3.3)
is equivalent to t² < 1 and positivity of the Schur complement, after
multiplication by 1 − t². A positive definite member always has x₀ > 0.

The three residual quadratics in §3.4 are the intersections with Qᵢ, Qₛ₁
and Qₛ₂ off the double line. Their discriminant signs decide whether they
give two distinct real points. The first discriminant below is computed
from the displayed quadratic for Qᵢ. At t = ±1 the two other signs are
tested after eliminating the linear equation
a₀ + t a₂ + a₁ u + (a₃ − t) v = 0 and completing the square.
When a₁ and a₃ are nonzero these residual intersections are finite and a
positive test gives two distinct real isolated rank-two points (nodes in
the terminology of the paper). These coordinate conditions are dense;
the closure includes the corresponding exceptional parameters.
-/

namespace OMA.S_arxiv_1810_11235

abbrev Coefficients := Fin 4 → ℝ

def offDiagonal (a : Coefficients) (u t v : ℝ) : ℝ :=
  a 0 + a 1 * u + a 2 * t + (a 3 - t) * v

def schurNumerator (a b : Coefficients) (u t v : ℝ) : ℝ :=
  (1 - t ^ 2) * (b 0 + b 1 * u + b 2 * t + b 3 * v - u ^ 2 - v ^ 2) -
    offDiagonal a u t v ^ 2

def hasDefiniteMember (a b : Coefficients) : Prop :=
  ∃ u t v : ℝ, t ^ 2 < 1 ∧ 0 < schurNumerator a b u t v

def indefiniteDiscriminant (a b : Coefficients) : ℝ :=
  (b 3 - 2 * a 2) ^ 2 + 8 * a 3 * b 2

noncomputable def residualTest (a b : Coefficients) (t : ℝ) : ℝ :=
  (1 - t ^ 2 + a 1 ^ 2 + (a 3 - t) ^ 2) *
      (b 0 + b 2 * t + (b 1 ^ 2 + b 3 ^ 2) / 4) -
    (a 0 + a 2 * t + (a 1 * b 1 + (a 3 - t) * b 3) / 2) ^ 2

def hasTwoRealIsolatedNodes (a b : Coefficients) : Prop :=
  a 1 ≠ 0 ∧ a 3 ≠ 0 ∧
    (0 < indefiniteDiscriminant a b ∨ 0 < residualTest a b (-1) ∨ 0 < residualTest a b 1)

theorem main : ∀ a b : Coefficients, hasDefiniteMember a b →
    (a, b) ∈ closure {p : Coefficients × Coefficients |
      hasDefiniteMember p.1 p.2 ∧ hasTwoRealIsolatedNodes p.1 p.2} := by sorry

end OMA.S_arxiv_1810_11235
