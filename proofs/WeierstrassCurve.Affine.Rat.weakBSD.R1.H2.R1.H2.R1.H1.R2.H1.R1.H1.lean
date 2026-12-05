import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-!
# Prime-torsion homogeneous representatives of Tate–Shafarevich classes

Credit: @samuelkahessay (Kummer lift and assembly), LANA Project (point division),
@carterleffen (degree-one cohomology and continuity of geometric Galois orbits).

For a representing cycle c, choose a homogeneous zero-cochain b with d b = p • c.
Divide b(1) by p in the geometric point group and take the Galois orbit of this
division point. Equivariance identifies p times that orbit with b. Subtracting
the orbit's coboundary gives the required representative.

The point division proof is adapted from the LANA Project, copyright 2026,
licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0), at
https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a/Iut.
It uses Torsion/{Identities,EDS,Count,Divisible}.lean, the change of variables
from Cor312/ThetaData/VariableChangePoint.lean and the square completion from
Tower/IntegralTorsion.lean. The needed declarations are assembled into this
file and adapted to the pinned mathlib. The fibre-counting argument is omitted.

The cokernel lemmas and continuity of geometric orbits are by @carterleffen,
from proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean in the
open-math-agents repository (DegreeOne and ShaKummer sections).
-/

namespace Iut.Torsion.Ident

variable {F : Type*} [Field F] [NeZero (2 : F)]

theorem four_ne_zero' : (4 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h h

theorem eight_ne_zero' : (8 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (mul_ne_zero h h) h

theorem c32_ne_zero' : (32 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (32 : F) = 2 ^ 5 := by norm_num
  rw [this]; exact pow_ne_zero _ h

theorem c128_ne_zero' : (128 : F) ≠ 0 := by
  have h := NeZero.ne (2 : F)
  have : (128 : F) = 2 ^ 7 := by norm_num
  rw [this]; exact pow_ne_zero _ h

/-- `Ψ₃(t) = 3t⁴ + b₂t³ + 3b₄t² + 3b₆t + b₈` for `a₁ = a₃ = 0`. -/
def Ψ₃v (a₂ a₄ a₆ t : F) : F :=
  3 * t ^ 4 + 4 * a₂ * t ^ 3 + 6 * a₄ * t ^ 2 + 12 * a₆ * t + (4 * a₂ * a₆ - a₄ ^ 2)

/-- `preΨ₄(t)` for `a₁ = a₃ = 0`. -/
def preΨ₄v (a₂ a₄ a₆ t : F) : F :=
  2 * t ^ 6 + 4 * a₂ * t ^ 5 + 10 * a₄ * t ^ 4 + 40 * a₆ * t ^ 3 +
    10 * (4 * a₂ * a₆ - a₄ ^ 2) * t ^ 2 + (4 * a₂ * (4 * a₂ * a₆ - a₄ ^ 2) - 8 * a₄ * a₆) * t +
    (2 * a₄ * (4 * a₂ * a₆ - a₄ ^ 2) - 16 * a₆ ^ 2)

/-- The sum `x(Q+P) + x(Q−P)` times `(X − x)²`, a polynomial in `X`, `x`. -/
def sumv (a₂ a₄ a₆ X x : F) : F :=
  2 * (X + x) * (X * x) + 4 * a₂ * (X * x) + 2 * a₄ * (X + x) + 4 * a₆

section

variable {a₂ a₄ a₆ X Y x y lp lm mu : F}
  (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
  (hX : X ≠ x) (hp : lp * (X - x) = Y - y) (hm : lm * (X - x) = Y + y)
  (hmu : mu * (2 * Y) = 3 * X ^ 2 + 2 * a₂ * X + a₄)

omit [NeZero (2 : F)] in
include hX hp hm in
/-- `(x(Q−P) − x(Q+P))·(X − x)² = 2Y·2y`. -/
theorem chord_diff :
    ((lm ^ 2 - a₂ - X - x) - (lp ^ 2 - a₂ - X - x)) * (X - x) ^ 2 = 4 * Y * y := by
  have h : (X - x) ^ 4 * ((((lm ^ 2 - a₂ - X - x) - (lp ^ 2 - a₂ - X - x)) * (X - x) ^ 2) -
      4 * Y * y) = 0 := by
    linear_combination (-X^5*lp - X^4*Y + 5*X^4*lp*x + X^4*y + 4*X^3*Y*x - 10*X^3*lp*x^2 -
      4*X^3*x*y - 6*X^2*Y*x^2 +
      10*X^2*lp*x^3 + 6*X^2*x^2*y + 4*X*Y*x^3 - 5*X*lp*x^4 - 4*X*x^3*y - Y*x^4 + lp*x^5 + x^4*y) *
      hp + (X^5*lm + X^4*Y - 5*X^4*lm*x + X^4*y - 4*X^3*Y*x + 10*X^3*lm*x^2 - 4*X^3*x*y +
      6*X^2*Y*x^2 - 10*X^2*lm*x^3 + 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lm*x^4 - 4*X*x^3*y + Y*x^4 -
      lm*x^5 + x^4*y) * hm
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

omit [NeZero (2 : F)] in
include hQ hP hX hp hm in
/-- `(x(Q+P) + x(Q−P))·(X − x)² = sumv`. -/
theorem chord_sum :
    ((lp ^ 2 - a₂ - X - x) + (lm ^ 2 - a₂ - X - x)) * (X - x) ^ 2 = sumv a₂ a₄ a₆ X x := by
  have h : (X - x) ^ 4 * ((((lp ^ 2 - a₂ - X - x) + (lm ^ 2 - a₂ - X - x)) * (X - x) ^ 2) -
      sumv a₂ a₄ a₆ X x) = 0 := by
    unfold sumv
    linear_combination (X^5*lp + X^4*Y - 5*X^4*lp*x - X^4*y - 4*X^3*Y*x + 10*X^3*lp*x^2 +
      4*X^3*x*y + 6*X^2*Y*x^2 -
      10*X^2*lp*x^3 - 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lp*x^4 + 4*X*x^3*y + Y*x^4 - lp*x^5 - x^4*y) *
      hp + (X^5*lm + X^4*Y - 5*X^4*lm*x + X^4*y - 4*X^3*Y*x + 10*X^3*lm*x^2 - 4*X^3*x*y +
      6*X^2*Y*x^2 - 10*X^2*lm*x^3 + 6*X^2*x^2*y - 4*X*Y*x^3 + 5*X*lm*x^4 - 4*X*x^3*y + Y*x^4 -
      lm*x^5 + x^4*y) * hm + (2*X^4 - 8*X^3*x + 12*X^2*x^2 - 8*X*x^3 + 2*x^4) * hQ + (2*X^4 -
      8*X^3*x + 12*X^2*x^2 - 8*X*x^3 + 2*x^4) * hP
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

include hQ hmu in
/-- `x(2Q)·(2Y)² = X·(2Y)² − Ψ₃(X)`. -/
theorem double_X (hY : Y ≠ 0) :
    (mu ^ 2 - a₂ - 2 * X) * (4 * Y ^ 2) = X * (4 * Y ^ 2) - Ψ₃v a₂ a₄ a₆ X := by
  have h : 4 * Y ^ 2 *
      ((mu ^ 2 - a₂ - 2 * X) * (4 * Y ^ 2) - (X * (4 * Y ^ 2) - Ψ₃v a₂ a₄ a₆ X)) = 0 := by
    unfold Ψ₃v
    linear_combination (12*X^2*Y^2 + 8*X*Y^2*a₂ + 8*Y^3*mu + 4*Y^2*a₄) * hmu + (-48*X*Y^2 -
      16*Y^2*a₂) * hQ
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h four_ne_zero'
    · exact absurd h (pow_ne_zero _ hY)
  · exact sub_eq_zero.mp h

include hQ hmu in
/-- `2y(2Q)·(2Y)³ = preΨ₄(X)`. -/
theorem double_Y (hY : Y ≠ 0) :
    2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (8 * Y ^ 3) = preΨ₄v a₂ a₄ a₆ X := by
  have h : 8 * Y ^ 3 *
      (2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (8 * Y ^ 3) - preΨ₄v a₂ a₄ a₆ X) = 0 := by
    unfold preΨ₄v
    linear_combination (-144*X^4*Y^3 - 192*X^3*Y^3*a₂ - 96*X^2*Y^4*mu - 64*X^2*Y^3*a₂^2 -
      96*X^2*Y^3*a₄ + 192*X*Y^5 -
      64*X*Y^4*a₂*mu - 64*X*Y^3*a₂*a₄ + 64*Y^5*a₂ - 64*Y^5*mu^2 - 32*Y^4*a₄*mu - 16*Y^3*a₄^2) * hmu
      + (448*X^3*Y^3 + 448*X^2*Y^3*a₂ + 128*X*Y^3*a₂^2 + 64*X*Y^3*a₄ - 128*Y^5 + 64*Y^3*a₂*a₄ -
      128*Y^3*a₆) * hQ
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h eight_ne_zero'
    · exact absurd h (pow_ne_zero _ hY)
  · exact sub_eq_zero.mp h

include hQ hP hX hp hm hmu in
/-- `(x − x(2Q))·(2Y)² = (x − X)²(X − x(Q+P))(x(Q−P) − X)`. -/
theorem double_X_sub (hY : Y ≠ 0) :
    (x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) =
      (x - X) ^ 2 * (X - (lp ^ 2 - a₂ - X - x)) * ((lm ^ 2 - a₂ - X - x) - X) := by
  have h : 4 * Y ^ 2 * (X - x) ^ 4 * ((x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) -
      (x - X) ^ 2 * (X - (lp ^ 2 - a₂ - X - x)) * ((lm ^ 2 - a₂ - X - x) - X)) = 0 := by
    linear_combination (-12*X^6*Y^2 - 8*X^5*Y^2*a₂ + 48*X^5*Y^2*x - 8*X^4*Y^3*mu + 32*X^4*Y^2*a₂*x
      - 4*X^4*Y^2*a₄ -
      72*X^4*Y^2*x^2 + 32*X^3*Y^3*mu*x - 48*X^3*Y^2*a₂*x^2 + 16*X^3*Y^2*a₄*x + 48*X^3*Y^2*x^3 -
      48*X^2*Y^3*mu*x^2 + 32*X^2*Y^2*a₂*x^3 - 24*X^2*Y^2*a₄*x^2 - 12*X^2*Y^2*x^4 + 32*X*Y^3*mu*x^3 -
      8*X*Y^2*a₂*x^4 + 16*X*Y^2*a₄*x^3 - 8*Y^3*mu*x^4 - 4*Y^2*a₄*x^4) * hmu + (-8*X^6*Y^2*lp -
      8*X^5*Y^3 - 4*X^5*Y^2*a₂*lp + 4*X^5*Y^2*lm^2*lp + 36*X^5*Y^2*lp*x + 8*X^5*Y^2*y - 4*X^4*Y^3*a₂
      + 4*X^4*Y^3*lm^2 + 28*X^4*Y^3*x + 20*X^4*Y^2*a₂*lp*x + 4*X^4*Y^2*a₂*y - 20*X^4*Y^2*lm^2*lp*x -
      4*X^4*Y^2*lm^2*y - 60*X^4*Y^2*lp*x^2 - 28*X^4*Y^2*x*y + 16*X^3*Y^3*a₂*x - 16*X^3*Y^3*lm^2*x -
      32*X^3*Y^3*x^2 - 40*X^3*Y^2*a₂*lp*x^2 - 16*X^3*Y^2*a₂*x*y + 40*X^3*Y^2*lm^2*lp*x^2 +
      16*X^3*Y^2*lm^2*x*y + 40*X^3*Y^2*lp*x^3 + 32*X^3*Y^2*x^2*y - 24*X^2*Y^3*a₂*x^2 +
      24*X^2*Y^3*lm^2*x^2 + 8*X^2*Y^3*x^3 + 40*X^2*Y^2*a₂*lp*x^3 + 24*X^2*Y^2*a₂*x^2*y -
      40*X^2*Y^2*lm^2*lp*x^3 - 24*X^2*Y^2*lm^2*x^2*y - 8*X^2*Y^2*x^3*y + 16*X*Y^3*a₂*x^3 -
      16*X*Y^3*lm^2*x^3 + 8*X*Y^3*x^4 - 20*X*Y^2*a₂*lp*x^4 - 16*X*Y^2*a₂*x^3*y +
      20*X*Y^2*lm^2*lp*x^4 + 16*X*Y^2*lm^2*x^3*y - 12*X*Y^2*lp*x^5 - 8*X*Y^2*x^4*y - 4*Y^3*a₂*x^4 +
      4*Y^3*lm^2*x^4 - 4*Y^3*x^5 + 4*Y^2*a₂*lp*x^5 + 4*Y^2*a₂*x^4*y - 4*Y^2*lm^2*lp*x^5 -
      4*Y^2*lm^2*x^4*y + 4*Y^2*lp*x^6 + 4*Y^2*x^5*y) * hp + (-8*X^6*Y^2*lm - 8*X^5*Y^3 -
      4*X^5*Y^2*a₂*lm + 36*X^5*Y^2*lm*x - 8*X^5*Y^2*y - 4*X^4*Y^3*a₂ + 28*X^4*Y^3*x +
      20*X^4*Y^2*a₂*lm*x - 4*X^4*Y^2*a₂*y - 60*X^4*Y^2*lm*x^2 + 28*X^4*Y^2*x*y + 4*X^3*Y^4*lm +
      16*X^3*Y^3*a₂*x - 8*X^3*Y^3*lm*y - 32*X^3*Y^3*x^2 - 40*X^3*Y^2*a₂*lm*x^2 + 16*X^3*Y^2*a₂*x*y +
      40*X^3*Y^2*lm*x^3 + 4*X^3*Y^2*lm*y^2 - 32*X^3*Y^2*x^2*y + 4*X^2*Y^5 - 12*X^2*Y^4*lm*x -
      4*X^2*Y^4*y - 24*X^2*Y^3*a₂*x^2 + 24*X^2*Y^3*lm*x*y + 8*X^2*Y^3*x^3 - 4*X^2*Y^3*y^2 +
      40*X^2*Y^2*a₂*lm*x^3 - 24*X^2*Y^2*a₂*x^2*y - 12*X^2*Y^2*lm*x*y^2 + 8*X^2*Y^2*x^3*y +
      4*X^2*Y^2*y^3 - 8*X*Y^5*x + 12*X*Y^4*lm*x^2 + 8*X*Y^4*x*y + 16*X*Y^3*a₂*x^3 -
      24*X*Y^3*lm*x^2*y + 8*X*Y^3*x^4 + 8*X*Y^3*x*y^2 - 20*X*Y^2*a₂*lm*x^4 + 16*X*Y^2*a₂*x^3*y -
      12*X*Y^2*lm*x^5 + 12*X*Y^2*lm*x^2*y^2 + 8*X*Y^2*x^4*y - 8*X*Y^2*x*y^3 + 4*Y^5*x^2 -
      4*Y^4*lm*x^3 - 4*Y^4*x^2*y - 4*Y^3*a₂*x^4 + 8*Y^3*lm*x^3*y - 4*Y^3*x^5 - 4*Y^3*x^2*y^2 +
      4*Y^2*a₂*lm*x^5 - 4*Y^2*a₂*x^4*y + 4*Y^2*lm*x^6 - 4*Y^2*lm*x^3*y^2 - 4*Y^2*x^5*y +
      4*Y^2*x^2*y^3) * hm + (20*X^5*Y^2 + 24*X^5*a₂*x^2 + 24*X^5*a₄*x + 24*X^5*a₆ + 24*X^5*x^3 -
      24*X^5*y^2 + 12*X^4*Y^2*a₂ - 64*X^4*Y^2*x + 16*X^4*a₂^2*x^2 + 16*X^4*a₂*a₄*x + 16*X^4*a₂*a₆ -
      56*X^4*a₂*x^3 - 16*X^4*a₂*y^2 - 72*X^4*a₄*x^2 - 72*X^4*a₆*x - 72*X^4*x^4 + 72*X^4*x*y^2 -
      40*X^3*Y^2*a₂*x + 4*X^3*Y^2*a₄ + 68*X^3*Y^2*x^2 - 48*X^3*a₂^2*x^3 - 40*X^3*a₂*a₄*x^2 -
      48*X^3*a₂*a₆*x + 24*X^3*a₂*x^4 + 48*X^3*a₂*x*y^2 + 8*X^3*a₄^2*x + 8*X^3*a₄*a₆ + 80*X^3*a₄*x^3
      - 8*X^3*a₄*y^2 + 72*X^3*a₆*x^2 + 72*X^3*x^5 - 72*X^3*x^2*y^2 + 4*X^2*Y^4 + 52*X^2*Y^2*a₂*x^2 -
      8*X^2*Y^2*a₄*x + 4*X^2*Y^2*a₆ - 16*X^2*Y^2*x^3 - 8*X^2*Y^2*y^2 + 52*X^2*a₂^2*x^4 +
      32*X^2*a₂*a₄*x^3 + 56*X^2*a₂*a₆*x^2 + 32*X^2*a₂*x^5 - 56*X^2*a₂*x^2*y^2 - 20*X^2*a₄^2*x^2 -
      16*X^2*a₄*a₆*x - 40*X^2*a₄*x^4 + 16*X^2*a₄*x*y^2 + 4*X^2*a₆^2 - 16*X^2*a₆*x^3 - 8*X^2*a₆*y^2 -
      20*X^2*x^6 + 16*X^2*x^3*y^2 + 4*X^2*y^4 - 8*X*Y^4*x - 32*X*Y^2*a₂*x^3 + 4*X*Y^2*a₄*x^2 -
      8*X*Y^2*a₆*x - 16*X*Y^2*x^4 + 16*X*Y^2*x*y^2 - 24*X*a₂^2*x^5 - 8*X*a₂*a₄*x^4 - 32*X*a₂*a₆*x^3
      - 32*X*a₂*x^6 + 32*X*a₂*x^3*y^2 + 16*X*a₄^2*x^3 + 8*X*a₄*a₆*x^2 + 8*X*a₄*x^5 - 8*X*a₄*x^2*y^2
      - 8*X*a₆^2*x - 16*X*a₆*x^4 + 16*X*a₆*x*y^2 - 8*X*x^7 + 16*X*x^4*y^2 - 8*X*x*y^4 + 4*Y^4*x^2 +
      8*Y^2*a₂*x^4 + 4*Y^2*a₆*x^2 + 8*Y^2*x^5 - 8*Y^2*x^2*y^2 + 4*a₂^2*x^6 + 8*a₂*a₆*x^4 + 8*a₂*x^7
      - 8*a₂*x^4*y^2 - 4*a₄^2*x^4 + 4*a₆^2*x^2 + 8*a₆*x^5 - 8*a₆*x^2*y^2 + 4*x^8 - 8*x^5*y^2 +
      4*x^2*y^4) * hQ + (-24*X^8 - 40*X^7*a₂ + 72*X^7*x - 16*X^6*a₂^2 + 120*X^6*a₂*x - 32*X^6*a₄ -
      72*X^6*x^2 + 48*X^5*a₂^2*x - 24*X^5*a₂*a₄ - 124*X^5*a₂*x^2 + 92*X^5*a₄*x - 28*X^5*a₆ +
      20*X^5*x^3 + 4*X^5*y^2 - 52*X^4*a₂^2*x^2 + 68*X^4*a₂*a₄*x - 20*X^4*a₂*a₆ + 44*X^4*a₂*x^3 +
      4*X^4*a₂*y^2 - 8*X^4*a₄^2 - 88*X^4*a₄*x^2 + 80*X^4*a₆*x + 8*X^4*x^4 - 8*X^4*x*y^2 +
      24*X^3*a₂^2*x^3 - 68*X^3*a₂*a₄*x^2 + 56*X^3*a₂*a₆*x + 4*X^3*a₂*x^4 - 8*X^3*a₂*x*y^2 +
      20*X^3*a₄^2*x - 12*X^3*a₄*a₆ + 24*X^3*a₄*x^3 + 4*X^3*a₄*y^2 - 76*X^3*a₆*x^2 - 4*X^3*x^5 +
      4*X^3*x^2*y^2 - 4*X^2*a₂^2*x^4 + 28*X^2*a₂*a₄*x^3 - 56*X^2*a₂*a₆*x^2 - 4*X^2*a₂*x^5 +
      4*X^2*a₂*x^2*y^2 - 16*X^2*a₄^2*x^2 + 28*X^2*a₄*a₆*x + 8*X^2*a₄*x^4 - 8*X^2*a₄*x*y^2 -
      4*X^2*a₆^2 + 20*X^2*a₆*x^3 + 4*X^2*a₆*y^2 - 4*X*a₂*a₄*x^4 + 24*X*a₂*a₆*x^3 + 4*X*a₄^2*x^3 -
      20*X*a₄*a₆*x^2 - 4*X*a₄*x^5 + 4*X*a₄*x^2*y^2 + 8*X*a₆^2*x + 8*X*a₆*x^4 - 8*X*a₆*x*y^2 -
      4*a₂*a₆*x^4 + 4*a₄*a₆*x^3 - 4*a₆^2*x^2 - 4*a₆*x^5 + 4*a₆*x^2*y^2) * hP
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h four_ne_zero'
      · exact absurd h (pow_ne_zero _ hY)
    · exact absurd h (pow_ne_zero _ (sub_ne_zero.mpr hX))
  · exact sub_eq_zero.mp h

include hQ hP hX hp hm hmu in
/-- `ψ₂(2Q)ψ₂(Q)³ψ₂(P) = (x−X)⁴((x(Q−P) − X)²ψ₂(Q+P) − (X − x(Q+P))²ψ₂(Q−P))`. -/
theorem double_Y_mul (hY : Y ≠ 0) :
    2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (2 * Y) ^ 3 * (2 * y) =
      (x - X) ^ 4 * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) +
        Y))) - (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y)))) :=
        by
  have hD := chord_diff (a₂ := a₂) hX hp hm
  have hS := chord_sum hQ hP hX hp hm
  have hI2 := double_X hQ hmu hY
  have hI3 := double_Y hQ hmu hY
  have hI5 := double_X_sub hQ hP hX hp hm hmu hY
  have hL : (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * (X - x) = Y *
    (((lm ^ 2 - a₂ - X - x) - X) + (X - (lp ^ 2 - a₂ - X - x))) - y * (((lm ^ 2 - a₂ - X - x) - X) -
    (X - (lp ^ 2 - a₂ - X - x))) := by
    linear_combination ((lm ^ 2 - a₂ - X - x) - X) * hp + (X - (lp ^ 2 - a₂ - X - x)) * hm
  have hA : (x - (mu ^ 2 - a₂ - 2 * X)) * (4 * Y ^ 2) = (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) *
    (x - X) + Ψ₃v a₂ a₄ a₆ X) := by
    linear_combination (-1 : F) * hI2 + 4 * (x - X) * hQ
  have hYpm : ((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) + Y))) -
    (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y))) =
      2 * ((lm ^ 2 - a₂ - X - x) - X) * (X - (lp ^ 2 - a₂ - X - x)) * (lp * ((lm ^ 2 - a₂ - X - x)
        - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) - 2 * Y * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 - (X -
        (lp ^ 2 - a₂ - X - x)) ^ 2) := by ring
  have key : (X - x) * preΨ₄v a₂ a₄ a₆ X =
      (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * (4 * (X ^ 3 + a₂ * X ^
        2 + a₄ * X + a₆) - (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2)) - 4 * (X ^ 3 + a₂ * X ^ 2 + a₄
        * X + a₆) * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * (X - x) := by
    unfold preΨ₄v Ψ₃v sumv; ring
  have h : (X - x) * (2 * (-(mu * ((mu ^ 2 - a₂ - 2 * X) - X) + Y)) * (2 * Y) ^ 3 * (2 * y) -
      (x - X) ^ 4 * (((lm ^ 2 - a₂ - X - x) - X) ^ 2 * (2 * (-(lp * ((lp ^ 2 - a₂ - X - x) - X) +
        Y))) - (X - (lp ^ 2 - a₂ - X - x)) ^ 2 * (2 * (-(lm * ((lm ^ 2 - a₂ - X - x) - X) + Y))))) =
        0 := by
    linear_combination 2 * y * (X - x) * hI3 - 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x -
      X) + Ψ₃v a₂ a₄ a₆ X) * Y * hD + 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂
      a₄ a₆ X) * y * hS
      - 8 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * y * hQ + 2 * (X
        - x) ^ 3 * (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * hI5 - 2 *
        (X - x) ^ 3 * (lp * ((lm ^ 2 - a₂ - X - x) - X) + lm * (X - (lp ^ 2 - a₂ - X - x))) * hA
      - 2 * (X - x) ^ 2 * (4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) * (x - X) + Ψ₃v a₂ a₄ a₆ X) * hL
        + 2 * Y * (X - x) * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * hD
      + 2 * Y * (X - x) ^ 3 * (((lm ^ 2 - a₂ - X - x) - X) + (X - (lp ^ 2 - a₂ - X - x))) * hS + 8
        * y * (sumv a₂ a₄ a₆ X x - 2 * X * (X - x) ^ 2) * (X - x) * hQ - (X - x) ^ 5 * hYpm
      + 2 * y * key
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (sub_ne_zero.mpr hX)
  · exact sub_eq_zero.mp h

end

section

variable {a₂ a₄ a₆ X Y x y lam nu : F}
  (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
  (hX : X ≠ x) (hl : lam * (X - x) = Y - y) (hn : nu * (x - X) = y + Y)

include hQ hP hl hn in
/-- The `ψ₂`-coordinate of `Q + Q'` for `Q = (X, Y)`, `Q' = (x, y)`: with `R = Q' − Q =
(xR, yR)` and `Q + Q' = (Xs, Ys)`,
`2Ys(X − x)³·2yR = (x − X)(4Y²(xR − x)² − 4y²(xR − X)²) + 16 yR Y y (Y − y)`. -/
theorem odd_Y :
    2 * (-(lam * ((lam ^ 2 - a₂ - X - x) - X) + Y)) * (X - x) ^ 3 *
        (2 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y))) =
      (x - X) * (4 * Y ^ 2 * ((nu ^ 2 - a₂ - x - X) - x) ^ 2 -
          4 * y ^ 2 * ((nu ^ 2 - a₂ - x - X) - X) ^ 2) +
        16 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y)) * Y * y * (Y - y) := by
  have h2Y : Y * 2 = (lam - nu) * (X - x) := by linear_combination (-1 : F) * hl - hn
  have h2y : y * 2 = -(lam + nu) * (X - x) := by linear_combination hl - hn
  have hg1 : (lam - nu) ^ 2 * (X - x) ^ 2 = 4 * (X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆) := by
    linear_combination 4 * hQ - (2 * Y + (lam - nu) * (X - x)) * h2Y
  have hg2 : (lam + nu) ^ 2 * (X - x) ^ 2 = 4 * (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
    linear_combination 4 * hP - (2 * y - (lam + nu) * (X - x)) * h2y
  have h : (32 : F) * (2 * (-(lam * ((lam ^ 2 - a₂ - X - x) - X) + Y)) * (X - x) ^ 3 *
        (2 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y))) -
      ((x - X) * (4 * Y ^ 2 * ((nu ^ 2 - a₂ - x - X) - x) ^ 2 -
          4 * y ^ 2 * ((nu ^ 2 - a₂ - x - X) - X) ^ 2) +
        16 * (-(nu * ((nu ^ 2 - a₂ - x - X) - x) + y)) * Y * y * (Y - y))) = 0 := by
    linear_combination (32*X^4*lam - 96*X^4*nu + 64*X^3*Y + 64*X^3*a₂*lam - 128*X^3*a₂*nu -
      64*X^3*lam*nu^2 +
      64*X^3*lam*x + 128*X^3*nu^3 + 64*X^3*y + 128*X^2*Y*a₂ - 128*X^2*Y*nu^2 + 192*X^2*Y*x +
      32*X^2*a₂^2*lam - 32*X^2*a₂^2*nu - 64*X^2*a₂*lam*nu^2 + 64*X^2*a₂*nu^3 + 192*X^2*a₂*nu*x +
      32*X^2*lam*nu^4 - 128*X^2*lam*nu*y - 96*X^2*lam*x^2 - 32*X^2*nu^5 - 192*X^2*nu^3*x +
      128*X^2*nu^2*y + 288*X^2*nu*x^2 - 192*X^2*x*y + 64*X*Y*a₂^2 - 128*X*Y*a₂*nu^2 + 128*X*Y*a₂*x +
      64*X*Y*nu^4 - 128*X*Y*nu^2*x - 256*X*Y*nu*y - 64*X*a₂^2*lam*x + 64*X*a₂^2*nu*x +
      128*X*a₂*lam*nu^2*x - 128*X*a₂*lam*nu*y - 192*X*a₂*lam*x^2 - 128*X*a₂*nu^3*x + 128*X*a₂*nu^2*y
      - 64*X*lam*nu^4*x + 128*X*lam*nu^3*y + 192*X*lam*nu^2*x^2 - 128*X*lam*nu*x*y - 128*X*lam*x^3 +
      128*X*lam*y^2 + 64*X*nu^5*x - 128*X*nu^4*y + 128*X*nu^2*x*y - 192*X*nu*x^3 + 128*X*nu*y^2 +
      192*X*x^2*y - 64*Y*a₂^2*x + 128*Y*a₂*nu^2*x - 256*Y*a₂*nu*y - 256*Y*a₂*x^2 - 64*Y*nu^4*x +
      256*Y*nu^3*y + 256*Y*nu^2*x^2 - 512*Y*nu*x*y - 256*Y*x^3 + 256*Y*y^2 + 32*a₂^2*lam*x^2 -
      32*a₂^2*nu*x^2 - 64*a₂*lam*nu^2*x^2 + 128*a₂*lam*nu*x*y + 128*a₂*lam*x^3 + 64*a₂*nu^3*x^2 -
      128*a₂*nu^2*x*y - 64*a₂*nu*x^3 + 256*a₂*nu*y^2 + 32*lam*nu^4*x^2 - 128*lam*nu^3*x*y -
      128*lam*nu^2*x^3 + 256*lam*nu*x^2*y + 128*lam*x^4 - 128*lam*x*y^2 - 32*nu^5*x^2 + 128*nu^4*x*y
      + 64*nu^3*x^3 - 256*nu^3*y^2 - 256*nu^2*x^2*y + 640*nu*x*y^2 - 64*x^3*y - 256*y^3) * h2Y +
      (32*X^4*lam + 96*X^4*nu + 64*X^3*a₂*lam + 128*X^3*a₂*nu - 128*X^3*lam^2*nu + 64*X^3*lam*nu^2 +
      64*X^3*lam*x - 128*X^3*nu^3 - 256*X^3*y + 32*X^2*a₂^2*lam + 32*X^2*a₂^2*nu -
      128*X^2*a₂*lam^2*nu + 64*X^2*a₂*lam*nu^2 - 64*X^2*a₂*nu^3 - 192*X^2*a₂*nu*x - 256*X^2*a₂*y +
      128*X^2*lam^2*nu^3 + 128*X^2*lam^2*y - 96*X^2*lam*nu^4 - 96*X^2*lam*x^2 + 32*X^2*nu^5 +
      192*X^2*nu^3*x + 128*X^2*nu^2*y - 288*X^2*nu*x^2 - 64*X*a₂^2*lam*x - 64*X*a₂^2*nu*x -
      64*X*a₂^2*y + 256*X*a₂*lam^2*nu*x - 128*X*a₂*lam*nu^2*x + 128*X*a₂*lam*nu*y - 192*X*a₂*lam*x^2
      + 128*X*a₂*nu^3*x + 128*X*a₂*x*y - 256*X*lam^2*nu^3*x + 384*X*lam^2*nu*x^2 - 256*X*lam^2*x*y +
      192*X*lam*nu^4*x - 128*X*lam*nu^3*y - 192*X*lam*nu^2*x^2 + 384*X*lam*nu*x*y - 128*X*lam*x^3 -
      128*X*lam*y^2 - 64*X*nu^5*x + 64*X*nu^4*y - 256*X*nu^2*x*y + 192*X*nu*x^3 + 128*X*nu*y^2 +
      192*X*x^2*y + 32*a₂^2*lam*x^2 + 32*a₂^2*nu*x^2 + 64*a₂^2*x*y - 128*a₂*lam^2*nu*x^2 +
      64*a₂*lam*nu^2*x^2 - 128*a₂*lam*nu*x*y + 128*a₂*lam*x^3 - 64*a₂*nu^3*x^2 + 64*a₂*nu*x^3 +
      128*a₂*x^2*y + 128*lam^2*nu^3*x^2 - 256*lam^2*nu*x^3 + 128*lam^2*x^2*y - 96*lam*nu^4*x^2 +
      128*lam*nu^3*x*y + 128*lam*nu^2*x^3 - 384*lam*nu*x^2*y + 128*lam*x^4 + 128*lam*x*y^2 +
      32*nu^5*x^2 - 64*nu^4*x*y - 64*nu^3*x^3 + 128*nu^2*x^2*y - 128*nu*x*y^2 + 64*x^3*y) * h2y
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h c32_ne_zero'
  · exact sub_eq_zero.mp h

end

section

variable {a₂ a₄ a₆ x y X Y nu : F}
  (hP : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) (hQ : Y ^ 2 = X ^ 3 + a₂ * X ^ 2 + a₄ * X + a₆)
  (hT : Y * (2 * y) = -2 * y ^ 2 - (3 * x ^ 2 + 2 * a₂ * x + a₄) * (X - x))
  (hD2 : X * (4 * y ^ 2) = (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 - 4 * y ^ 2 * (a₂ + 2 * x))
  (hn : nu * (X - x) = Y - y)

include hP hQ hT hD2 hn in
/-- The `ψ₂`-coordinate of `3P = 2P + P` for `P = (x, y)`, `2P = (X, Y)`, `3P = (x₃, y₃)`:
`2y₃(x − X)³ = 2y(4yY − (x − X)³ − 4Y²)`. The point `2P` is described by the tangent line
(`hT`) and the doubling formula for its `x`-coordinate (`hD2`). -/
theorem three_Y (hy : y ≠ 0) :
    2 * (-(nu * ((nu ^ 2 - a₂ - X - x) - X) + Y)) * (x - X) ^ 3 =
      2 * y * (4 * y * Y - (x - X) ^ 3 - 4 * Y ^ 2) := by
  have hE : (128 : F) * y ^ 7 * ((Y - y) ^ 3 - (a₂ + 2 * X + x) * (Y - y) * (X - x) ^ 2 +
      Y * (X - x) ^ 3 - y * (4 * y * Y + (X - x) ^ 3 - 4 * Y ^ 2)) = 0 := by
    linear_combination (128*Y*y^7 + 128*y^8) * hQ + (128*X*a₂*x*y^6 + 64*X*a₄*y^6 + 192*X*x^2*y^6
      - 64*a₂*x^2*y^6 +
      64*a₆*y^6 - 128*x^3*y^6 - 64*y^8) * hT + (64*X^2*y^6 - 128*X*x*y^6 - 32*a₂^2*x^3*y^4 -
      48*a₂*a₄*x^2*y^4 - 32*a₂*a₆*x*y^4 - 80*a₂*x^4*y^4 + 32*a₂*x*y^6 - 16*a₄^2*x*y^4 - 16*a₄*a₆*y^4
      - 64*a₄*x^3*y^4 + 16*a₄*y^6 - 48*a₆*x^2*y^4 - 48*x^5*y^4 + 112*x^2*y^6) * hD2 +
      (128*a₂^3*x^3*y^4 + 192*a₂^2*a₄*x^2*y^4 + 576*a₂^2*x^4*y^4 - 128*a₂^2*x*y^6 + 96*a₂*a₄^2*x*y^4
      + 576*a₂*a₄*x^3*y^4 - 64*a₂*a₄*y^6 + 864*a₂*x^5*y^4 - 576*a₂*x^2*y^6 + 16*a₄^3*y^4 +
      144*a₄^2*x^2*y^4 + 432*a₄*x^4*y^4 - 192*a₄*x*y^6 + 432*x^6*y^4 - 576*x^3*y^6) * hP
  have hE' : (Y - y) ^ 3 - (a₂ + 2 * X + x) * (Y - y) * (X - x) ^ 2 +
      Y * (X - x) ^ 3 - y * (4 * y * Y + (X - x) ^ 3 - 4 * Y ^ 2) = 0 := by
    rcases mul_eq_zero.mp hE with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h c128_ne_zero'
      · exact absurd h (pow_ne_zero _ hy)
    · exact h
  linear_combination (-4*X^3 - 2*X^2*a₂ + 2*X^2*nu^2 + 6*X^2*x + 2*X*Y*nu + 4*X*a₂*x - 4*X*nu^2*x
    - 2*X*nu*y + 2*Y^2
    - 2*Y*nu*x - 4*Y*y - 2*a₂*x^2 + 2*nu^2*x^2 + 2*nu*x*y - 2*x^3 + 2*y^2) * hn + 2 * hE'

end

end Iut.Torsion.Ident

namespace Iut.Torsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial


variable {F : Type*} [Field F] {W : Affine F}

/- ### The sequence `ψₙ(P)` -/

open scoped Classical in
/-- The value `ψₙ(x, y)` of the `n`-division polynomial at `(x, y)`, as the normalised EDS with
initial values `2y`, `Ψ₃(x)`, `preΨ₄(x)` (for `a₁ = a₃ = 0`). -/
noncomputable def eds (W : Affine F) (x y : F) (n : ℤ) : F :=
  normEDS (2 * y) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

open scoped Classical in
/-- The `2`-complement `cₙ` of the sequence `ψₙ(x, y)`: `ψₙ(P) cₙ = ψ₂ₙ(P)`. -/
noncomputable def edsC (W : Affine F) (x y : F) (n : ℤ) : F :=
  complEDS₂ (2 * y) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

section eds

variable (W : Affine F) (x y : F)

open scoped Classical in
@[simp] theorem eds_zero : eds W x y 0 = 0 := normEDS_zero ..
@[simp] theorem eds_one : eds W x y 1 = 1 := normEDS_one ..
@[simp] theorem eds_two : eds W x y 2 = 2 * y := normEDS_two ..
@[simp] theorem eds_three : eds W x y 3 = W.Ψ₃.eval x := normEDS_three ..
@[simp] theorem eds_four : eds W x y 4 = W.preΨ₄.eval x * (2 * y) := normEDS_four ..
@[simp] theorem eds_neg (n : ℤ) : eds W x y (-n) = -eds W x y n := normEDS_neg ..

open scoped Classical in
theorem eds_even (m : ℤ) : eds W x y (2 * m) * (2 * y) =
    eds W x y (m - 1) ^ 2 * eds W x y m * eds W x y (m + 2) -
      eds W x y (m - 2) * eds W x y m * eds W x y (m + 1) ^ 2 :=
  normEDS_even ..

open scoped Classical in
theorem eds_odd (m : ℤ) : eds W x y (2 * m + 1) =
    eds W x y (m + 2) * eds W x y m ^ 3 - eds W x y (m - 1) * eds W x y (m + 1) ^ 3 :=
  normEDS_odd ..

open scoped Classical in
theorem eds_mul_edsC (k : ℤ) : eds W x y k * edsC W x y k = eds W x y (2 * k) :=
  normEDS_mul_complEDS₂ ..

open scoped Classical in
theorem edsC_mul (k : ℤ) : edsC W x y k * (2 * y) =
    eds W x y (k - 1) ^ 2 * eds W x y (k + 2) - eds W x y (k - 2) * eds W x y (k + 1) ^ 2 :=
  complEDS₂_mul_b ..

open scoped Classical in
@[simp] theorem edsC_one : edsC W x y 1 = 2 * y := complEDS₂_one ..
@[simp] theorem edsC_two : edsC W x y 2 = W.preΨ₄.eval x := complEDS₂_two ..

open scoped Classical in
/-- `eₙ` is the value of Mathlib's `ψₙ` at `(x, y)`. -/
theorem eds_eq_evalEval (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (n : ℤ) :
    eds W x y n = (W.ψ n).evalEval x y := by
  rw [eds, WeierstrassCurve.ψ, ← coe_evalEvalRingHom, map_normEDS, coe_evalEvalRingHom,
    evalEval_C, evalEval_C, ψ₂, evalEval_polynomialY, ha₁, ha₃]
  ring_nf

open scoped Classical in
/-- `eds 5 = preΨ₄(x)(2y)⁴ − Ψ₃(x)³`. -/
theorem eds_five : eds W x y 5 = W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3 := by
  have := eds_odd W x y 2
  norm_num at this
  linear_combination this

open scoped Classical in
/-- `c₃ · 2y = (2y)²·e₅ − e₄²`. -/
theorem edsC_three_mul :
    edsC W x y 3 * (2 * y) =
      (2 * y) ^ 2 * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
        (W.preΨ₄.eval x * (2 * y)) ^ 2 := by
  have := edsC_mul W x y 3
  norm_num at this
  rw [this, eds_five]

/- ### The recursions in canonical index form -/

open scoped Classical in
theorem eds_two_mul_sub_one (m : ℤ) : eds W x y (2 * m - 1) =
    eds W x y (m + 1) * eds W x y (m - 1) ^ 3 - eds W x y (m - 2) * eds W x y m ^ 3 := by
  have := eds_odd W x y (m - 1)
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 by ring, show m - 1 + 2 = m + 1 by ring,
    show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at this
  exact this

open scoped Classical in
theorem eds_two_mul_add_two (m : ℤ) :
    eds W x y (2 * m + 2) = eds W x y (m + 1) * edsC W x y (m + 1) := by
  rw [eds_mul_edsC, show 2 * (m + 1) = 2 * m + 2 by ring]

open scoped Classical in
theorem eds_two_mul_sub_two (m : ℤ) :
    eds W x y (2 * m - 2) = eds W x y (m - 1) * edsC W x y (m - 1) := by
  rw [eds_mul_edsC, show 2 * (m - 1) = 2 * m - 2 by ring]

open scoped Classical in
theorem edsC_two_mul (m : ℤ) : edsC W x y (2 * m) * (2 * y) =
    eds W x y (2 * m - 1) ^ 2 * eds W x y (2 * m + 2) -
      eds W x y (2 * m - 2) * eds W x y (2 * m + 1) ^ 2 :=
  edsC_mul W x y (2 * m)

open scoped Classical in
theorem edsC_two_mul_add_one (m : ℤ) : edsC W x y (2 * m + 1) * (2 * y) =
    eds W x y (2 * m) ^ 2 * eds W x y (2 * m + 3) -
      eds W x y (2 * m - 1) * eds W x y (2 * m + 2) ^ 2 := by
  have := edsC_mul W x y (2 * m + 1)
  rw [show 2 * m + 1 - 1 = 2 * m by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
    show 2 * m + 1 - 2 = 2 * m - 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring] at this
  exact this

open scoped Classical in
theorem eds_two_mul_add_three (m : ℤ) : eds W x y (2 * m + 3) =
    eds W x y (m + 3) * eds W x y (m + 1) ^ 3 - eds W x y m * eds W x y (m + 2) ^ 3 := by
  have := eds_odd W x y (m + 1)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show m + 1 + 2 = m + 3 by ring,
    show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at this
  exact this

end eds

/- ### The curve `y² = x³ + a₂x² + a₄x + a₆` -/

section curve

variable [NeZero (2 : F)] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
include ha₁ ha₃

open scoped Classical in
omit [NeZero (2 : F)] in
theorem negY_eq (x y : F) : W.negY x y = -y := by
  simp [negY, ha₁, ha₃]

open scoped Classical in
omit [NeZero (2 : F)] in
theorem equation_iff₀ (x y : F) :
    W.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [equation_iff, ha₁, ha₃]; simp

open scoped Classical in
omit [NeZero (2 : F)] ha₃ in
theorem addX_eq (x₁ x₂ ℓ : F) : W.addX x₁ x₂ ℓ = ℓ ^ 2 - W.a₂ - x₁ - x₂ := by
  simp [addX, ha₁]

open scoped Classical in
omit [NeZero (2 : F)] in
theorem addY_eq (x₁ x₂ y₁ ℓ : F) :
    W.addY x₁ x₂ y₁ ℓ = -(ℓ * ((ℓ ^ 2 - W.a₂ - x₁ - x₂) - x₁) + y₁) := by
  simp [addY, negY, negAddY, addX, ha₁, ha₃]

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in
theorem slope_mul_of_X_ne {x₁ x₂ : F} (y₁ y₂ : F) (hx : x₁ ≠ x₂) :
    W.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
  rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

open scoped Classical in
theorem slope_mul_of_Y_ne {x₁ y₁ : F} (hy : y₁ ≠ 0) :
    W.slope x₁ x₁ y₁ y₁ * (2 * y₁) = 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ := by
  have hy' : y₁ ≠ W.negY x₁ y₁ := by
    rw [negY_eq ha₁ ha₃]
    intro h
    apply hy
    have : (2 : F) * y₁ = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)
  rw [slope_of_Y_ne rfl hy', negY_eq ha₁ ha₃, ha₁]
  have h2 : y₁ - -y₁ = 2 * y₁ := by ring
  rw [h2, div_mul_cancel₀ _ (mul_ne_zero (NeZero.ne 2) hy)]
  ring

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Ψ₃_eval (x : F) : W.Ψ₃.eval x = Ident.Ψ₃v W.a₂ W.a₄ W.a₆ x := by
  simp only [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈, ha₁, ha₃, Ident.Ψ₃v]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

open scoped Classical in
omit [NeZero (2 : F)] in
theorem preΨ₄_eval (x : F) : W.preΨ₄.eval x = Ident.preΨ₄v W.a₂ W.a₄ W.a₆ x := by
  simp only [WeierstrassCurve.preΨ₄, b₂, b₄, b₆, b₈, ha₁, ha₃, Ident.preΨ₄v]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

open scoped Classical in
/-- `y ≠ 0` is the condition `y ≠ −y` for a point not to be `2`-torsion. -/
theorem ne_negY_iff (x y : F) : y ≠ W.negY x y ↔ y ≠ 0 := by
  rw [negY_eq ha₁ ha₃]
  constructor
  · intro h hy; exact h (by rw [hy, neg_zero])
  · intro hy h
    apply hy
    have : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)

end curve

/- ### The claims about `n • P` -/

section main

variable [NeZero (2 : F)] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x y : F} (h : W.Nonsingular x y)

open scoped Classical in
/-- The description of `n • P` by the division polynomials at `P = (x, y)`: `eₙ = 0 → nP = 0`,
and if `eₙ ≠ 0` then `nP = (Xₙ, Yₙ)` with `Xₙ eₙ² = x eₙ² − eₙ₊₁ eₙ₋₁` and `2Yₙ eₙ³ = cₙ`. -/
def Good (n : ℕ) : Prop :=
  (eds W x y n = 0 → n • Point.some x y h = 0) ∧
  (eds W x y n ≠ 0 → ∃ (X Y : F) (hXY : W.Nonsingular X Y),
    n • Point.some x y h = Point.some X Y hXY ∧
    X * eds W x y n ^ 2 = x * eds W x y n ^ 2 - eds W x y (n + 1) * eds W x y (n - 1) ∧
    2 * Y * eds W x y n ^ 3 = edsC W x y n)

variable {h}

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.smul_eq_zero_iff {n : ℕ} (hg : Good h n) :
    n • Point.some x y h = 0 ↔ eds W x y n = 0 := by
  refine ⟨fun h0 => ?_, hg.1⟩
  by_contra hne
  obtain ⟨X, Y, hXY, hn, -, -⟩ := hg.2 hne
  rw [hn] at h0
  exact Point.some_ne_zero hXY h0

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.eds_ne_zero {n : ℕ} (hg : Good h n) (hn : n • Point.some x y h ≠ 0) :
    eds W x y n ≠ 0 :=
  fun h0 => hn (hg.1 h0)

open scoped Classical in
omit [NeZero (2 : F)] in
theorem Good.eds_eq_zero {n : ℕ} (hg : Good h n) (hn : n • Point.some x y h = 0) :
    eds W x y n = 0 :=
  hg.smul_eq_zero_iff.mp hn

variable (h)

open scoped Classical in
omit [NeZero (2 : F)] in
theorem good_zero : Good h 0 := by
  refine ⟨fun _ => zero_smul ℕ _, fun h0 => absurd (by simp) h0⟩

open scoped Classical in
omit [NeZero (2 : F)] in
theorem good_one : Good h 1 := by
  refine ⟨fun h0 => absurd h0 (by simp), fun _ => ⟨x, y, h, one_smul ℕ _, by simp, by simp⟩⟩

include ha₁ ha₃

open scoped Classical in
omit [NeZero (2 : F)] in
theorem hQ_of (hXY : W.Nonsingular x y) :
    y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
  (equation_iff₀ ha₁ ha₃ x y).mp hXY.1

open scoped Classical in
/-- `2P` for `y ≠ 0`, with its coordinates. -/
theorem two_smul_eq (hy : y ≠ 0) :
    2 • Point.some x y h =
      Point.some (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y))
        (nonsingular_add h h fun hxy => ((ne_negY_iff ha₁ ha₃ x y).mpr hy) hxy.2) := by
  rw [two_nsmul, Point.add_self_of_Y_ne ((ne_negY_iff ha₁ ha₃ x y).mpr hy)]

open scoped Classical in
theorem good_two (hy : y ≠ 0) : Good h 2 := by
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero (NeZero.ne 2) hy
  refine ⟨fun h0 => absurd h0 (by simpa using hb), fun _ => ?_⟩
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ h) hμ hy
  have hI3 := Ident.double_Y (hQ_of ha₁ ha₃ h) hμ hy
  refine ⟨_, _, _, two_smul_eq ha₁ ha₃ h hy, ?_, ?_⟩
  · rw [addX_eq ha₁]
    simp only [Nat.cast_ofNat, eds_two, Int.reduceAdd, eds_three, Int.reduceSub, eds_one,
      Ψ₃_eval ha₁ ha₃]
    linear_combination hI2
  · rw [addY_eq ha₁ ha₃]
    simp only [Nat.cast_ofNat, eds_two, edsC_two, preΨ₄_eval ha₁ ha₃]
    linear_combination hI3

open scoped Classical in
include h in
/-- The `x`-coordinate of `2P`: `x(2P)·(2y)² = x·(2y)² − Ψ₃(x)`. -/
theorem two_smul_X (hy : y ≠ 0) :
    W.addX x x (W.slope x x y y) * (2 * y) ^ 2 = x * (2 * y) ^ 2 - W.Ψ₃.eval x := by
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ h) hμ hy
  rw [addX_eq ha₁, Ψ₃_eval ha₁ ha₃]
  linear_combination hI2

open scoped Classical in
include h in
/-- The `y`-coordinate of `2P`: `2y(2P)·(2y)³ = preΨ₄(x)`. -/
theorem two_smul_Y (hy : y ≠ 0) :
    2 * W.addY x x y (W.slope x x y y) * (2 * y) ^ 3 = W.preΨ₄.eval x := by
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have hI3 := Ident.double_Y (hQ_of ha₁ ha₃ h) hμ hy
  rw [addY_eq ha₁ ha₃, preΨ₄_eval ha₁ ha₃]
  linear_combination hI3

open scoped Classical in
theorem good_three (hy : y ≠ 0) : Good h 3 := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := x) hy
  have h2P := two_smul_eq ha₁ ha₃ h hy
  have hX₂ := two_smul_X ha₁ ha₃ h hy
  have hY₂ := two_smul_Y ha₁ ha₃ h hy
  set μ := W.slope x x y y with hμdef
  set X₂ := W.addX x x μ with hX₂def
  set Y₂ := W.addY x x y μ with hY₂def
  obtain ⟨h₂, h2P⟩ : ∃ h₂ : W.Nonsingular X₂ Y₂, 2 • Point.some x y h = Point.some X₂ Y₂ h₂ :=
    ⟨_, h2P⟩
  have h3 : (3 : ℕ) • Point.some x y h = 2 • Point.some x y h + Point.some x y h := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul]
  have hc : (x - X₂) * (2 * y) ^ 2 = W.Ψ₃.eval x := by linear_combination -hX₂
  constructor
  · intro h0
    rw [Nat.cast_ofNat, eds_three] at h0
    have hX : X₂ = x := by
      have : (X₂ - x) * (2 * y) ^ 2 = 0 := by linear_combination -hc - h0
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' (pow_ne_zero _ hb)
    rcases (Point.X_eq_iff (h₁ := h₂) (h₂ := h)).mp hX with h1 | h1
    · exfalso
      have : 2 • Point.some x y h = Point.some x y h := by rw [h2P, h1]
      rw [two_nsmul, add_eq_right] at this
      exact Point.some_ne_zero h this
    · rw [h3, h2P, h1, neg_add_cancel]
  · intro hne
    rw [Nat.cast_ofNat, eds_three] at hne
    have hXx : X₂ ≠ x := by
      intro hX
      apply hne
      rw [← hc, hX, sub_self, zero_mul]
    have hp : W.slope X₂ x Y₂ y * (X₂ - x) = Y₂ - y := slope_mul_of_X_ne Y₂ y hXx
    have h3P : (3 : ℕ) • Point.some x y h =
        Point.some (W.addX X₂ x (W.slope X₂ x Y₂ y)) (W.addY X₂ x Y₂ (W.slope X₂ x Y₂ y))
          (nonsingular_add h₂ h fun hxy => hXx hxy.1) := by
      rw [h3, h2P, Point.add_of_X_ne hXx]
    -- `2P − P = P` gives the `x`-coordinate of `2P − P`
    have hm : W.slope X₂ x Y₂ (W.negY x y) * (X₂ - x) = Y₂ + y := by
      rw [slope_of_X_ne hXx, negY_eq ha₁ ha₃, div_mul_cancel₀ _ (sub_ne_zero.mpr hXx)]
      ring
    have hsub : Point.some X₂ Y₂ h₂ + -Point.some x y h = Point.some x y h := by
      rw [← h2P, two_nsmul, add_neg_cancel_right]
    rw [Point.neg_some, Point.add_of_X_ne hXx] at hsub
    have hsubX : W.addX X₂ x (W.slope X₂ x Y₂ (W.negY x y)) = x := (Point.some.inj hsub).1
    rw [addX_eq ha₁] at hsubX
    have hD := Ident.chord_diff (a₂ := W.a₂) hXx hp hm
    rw [hsubX] at hD
    set lp := W.slope X₂ x Y₂ y with hlp
    refine ⟨_, _, _, h3P, ?_, ?_⟩
    · -- the `x`-coordinate
      have e4 : eds W x y (3 + 1) = W.preΨ₄.eval x * (2 * y) := by norm_num
      have e2 : eds W x y (3 - 1) = 2 * y := by norm_num
      rw [Nat.cast_ofNat, eds_three, e4, e2, addX_eq ha₁, ← hc, ← hY₂]
      linear_combination (-16 * y ^ 4) * hD
    · -- the `y`-coordinate
      have hQ₂ := hQ_of ha₁ ha₃ h₂
      have hT : Y₂ * (2 * y) = -2 * y ^ 2 - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) * (X₂ - x) := by
        rw [hY₂def, hX₂def, addY_eq ha₁ ha₃, addX_eq ha₁]
        linear_combination (-(μ ^ 2 - W.a₂ - x - x - x)) * hμ
      have hD2 : X₂ * (4 * y ^ 2) =
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 - 4 * y ^ 2 * (W.a₂ + 2 * x) := by
        rw [hX₂def, addX_eq ha₁]
        linear_combination (μ * (2 * y) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) * hμ
      have hG3 := Ident.three_Y (hQ_of ha₁ ha₃ h) hQ₂ hT hD2 hp hy
      have hc3 : edsC W x y 3 = (2 * y) * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
          (W.preΨ₄.eval x) ^ 2 * (2 * y) := by
        have := edsC_three_mul W x y
        have h' : (edsC W x y 3 - ((2 * y) * (W.preΨ₄.eval x * (2 * y) ^ 4 - (W.Ψ₃.eval x) ^ 3) -
            (W.preΨ₄.eval x) ^ 2 * (2 * y))) * (2 * y) = 0 := by linear_combination this
        rcases mul_eq_zero.mp h' with h' | h'
        · exact sub_eq_zero.mp h'
        · exact absurd h' hb
      rw [Nat.cast_ofNat, eds_three, hc3, addY_eq ha₁ ha₃, ← hc, ← hY₂]
      linear_combination (2 * y) ^ 6 * hG3

/- ### The even step -/

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
/-- `Good n` when `eₙ = 0` and `n • P = 0`. -/
theorem good_of_eq_zero {n : ℕ} (h0 : eds W x y n = 0) (hn : n • Point.some x y h = 0) :
    Good h n :=
  ⟨fun _ => hn, fun hne => absurd h0 hne⟩

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
theorem smul_succ (k : ℕ) : (k + 1) • Point.some x y h = k • Point.some x y h + Point.some x y h :=
  succ_nsmul _ _

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
theorem smul_pred {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) • Point.some x y h = k • Point.some x y h - Point.some x y h := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, succ_nsmul, add_sub_cancel_right]

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in
/-- Coordinates of `Q + P` for `X ≠ x`. -/
theorem add_eq_of_X_ne {X Y : F} (hQ : W.Nonsingular X Y) (hX : X ≠ x) :
    Point.some X Y hQ + Point.some x y h =
      Point.some (W.addX X x (W.slope X x Y y)) (W.addY X x Y (W.slope X x Y y))
        (nonsingular_add hQ h fun hxy => hX hxy.1) :=
  Point.add_of_X_ne hX

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in
/-- Coordinates of `Q − P` for `X ≠ x`. -/
theorem sub_eq_of_X_ne {X Y : F} (hQ : W.Nonsingular X Y) (hX : X ≠ x) :
    Point.some X Y hQ - Point.some x y h =
      Point.some (W.addX X x (W.slope X x Y (W.negY x y)))
        (W.addY X x Y (W.slope X x Y (W.negY x y)))
        (nonsingular_add hQ ((nonsingular_neg ..).mpr h) fun hxy => hX hxy.1) := by
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hX]

open scoped Classical in
omit [NeZero (2 : F)] in
/-- The slope of the chord through `Q` and `−P`. -/
theorem slope_neg_mul {X Y : F} (hX : X ≠ x) :
    W.slope X x Y (W.negY x y) * (X - x) = Y + y := by
  rw [slope_of_X_ne hX, negY_eq ha₁ ha₃, div_mul_cancel₀ _ (sub_ne_zero.mpr hX)]
  ring

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
/-- If `Q = m • P = (X, Y)` with `(m − 1) • P ≠ 0` and `(m + 1) • P ≠ 0`, then `X ≠ x`. -/
theorem X_ne_of_smul {m : ℕ} (hm : 1 ≤ m) {X Y : F} {hQ : W.Nonsingular X Y}
    (hmP : m • Point.some x y h = Point.some X Y hQ)
    (h₁ : (m - 1) • Point.some x y h ≠ 0) (h₂ : (m + 1) • Point.some x y h ≠ 0) : X ≠ x := by
  intro hX
  rcases (Point.X_eq_iff (h₁ := hQ) (h₂ := h)).mp hX with h' | h'
  · apply h₁
    rw [smul_pred h hm, hmP, h', sub_self]
  · apply h₂
    rw [smul_succ h, hmP, h', neg_add_cancel]

open scoped Classical in
/-- Coordinates of `−(2 • P)` for `y ≠ 0`. -/
theorem neg_two_smul_eq (hy : y ≠ 0) :
    -(2 • Point.some x y h) =
      Point.some (W.addX x x (W.slope x x y y))
        (W.negY (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y)))
        ((nonsingular_neg ..).mpr
          (nonsingular_add h h fun hxy => ((ne_negY_iff ha₁ ha₃ x y).mpr hy) hxy.2)) := by
  rw [two_smul_eq ha₁ ha₃ h hy, Point.neg_some]

open scoped Classical in
/-- The even step of the induction: `Good (2m)` from `Good (m − 1)`, `Good m`, `Good (m + 1)`,
for `m ≥ 2`. -/
theorem good_even (hy : y ≠ 0) (m : ℕ) (hm : 2 ≤ m)
    (g₁ : Good h (m - 1)) (g₂ : Good h m) (g₃ : Good h (m + 1)) : Good h (2 * m) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hm1' : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  have hm1'' : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
  have hm2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
  have hm2' : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have hsmul : (2 * m) • Point.some x y h = 2 • (m • Point.some x y h) := mul_nsmul' _ _ _
  have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  -- the induction hypotheses in canonical index form
  unfold Good at g₁ g₃
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at g₁ g₃
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring, show (m : ℤ) + 1 - 1 = m by ring] at g₃
  rw [show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - 1 - 1 = m - 2 by ring] at g₁
  -- the recursions
  have r_c : eds W x y m * edsC W x y m = eds W x y (2 * m) := eds_mul_edsC W x y m
  have r_odd1 := eds_odd W x y m
  have r_odd2 := eds_two_mul_sub_one W x y m
  have r_C := edsC_two_mul W x y m
  have r_p2 := eds_two_mul_add_two W x y m
  have r_m2 := eds_two_mul_sub_two W x y m
  have r_cm := edsC_mul W x y m
  have r_cp := edsC_mul W x y (m + 1)
  have r_cmm := edsC_mul W x y (m - 1)
  rw [show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 - 1 = m by ring,
    show (m : ℤ) + 1 - 2 = m - 1 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r_cp
  rw [show (m : ℤ) - 1 - 1 = m - 2 by ring, show (m : ℤ) - 1 + 2 = m + 1 by ring,
    show (m : ℤ) - 1 - 2 = m - 3 by ring, show (m : ℤ) - 1 + 1 = m by ring] at r_cmm
  -- the `2`-multiples
  have h2P := two_smul_eq ha₁ ha₃ h hy
  have hX₂ := two_smul_X ha₁ ha₃ h hy
  have hY₂ := two_smul_Y ha₁ ha₃ h hy
  have hn2P := neg_two_smul_eq ha₁ ha₃ h hy
  set x₂ := W.addX x x (W.slope x x y y) with hx₂def
  set y₂ := W.addY x x y (W.slope x x y y) with hy₂def
  obtain ⟨h₂, h2P⟩ : ∃ h₂ : W.Nonsingular x₂ y₂, 2 • Point.some x y h = Point.some x₂ y₂ h₂ :=
    ⟨_, h2P⟩
  obtain ⟨h₂', hn2P⟩ : ∃ h₂' : W.Nonsingular x₂ (W.negY x₂ y₂),
      -(2 • Point.some x y h) = Point.some x₂ (W.negY x₂ y₂) h₂' := ⟨_, hn2P⟩
  have hny₂ : W.negY x₂ y₂ = -y₂ := negY_eq ha₁ ha₃ _ _
  have h2P0 : 2 • Point.some x y h ≠ 0 := by rw [h2P]; exact Point.some_ne_zero _
  -- case `eₘ = 0`
  by_cases hem : eds W x y m = 0
  · refine good_of_eq_zero h ?_ ?_
    · rw [hcast, ← r_c, hem, zero_mul]
    · rw [hsmul, g₂.1 hem, smul_zero]
  obtain ⟨X, Y, hQ, hmP, hX, hY⟩ := g₂.2 hem
  have hmP0 : m • Point.some x y h ≠ 0 := by rw [hmP]; exact Point.some_ne_zero _
  -- `e₂ₘ = 2Y eₘ⁴`
  have h3 : eds W x y (2 * m) = 2 * Y * eds W x y m ^ 4 := by
    linear_combination -r_c - eds W x y m * hY
  -- case `Y = 0`: `2Q = 0`
  by_cases hY0 : Y = 0
  · refine good_of_eq_zero h ?_ ?_
    · rw [hcast, h3, hY0]; ring
    · rw [hsmul, hmP, two_nsmul, Point.add_self_of_Y_eq]
      rw [negY_eq ha₁ ha₃, hY0, neg_zero]
  have hQY : Y ≠ W.negY X Y := (ne_negY_iff ha₁ ha₃ X Y).mpr hY0
  have he2m : eds W x y (2 * m) ≠ 0 := by
    rw [h3]; exact mul_ne_zero (mul_ne_zero h2 hY0) (pow_ne_zero _ hem)
  have hμ := slope_mul_of_Y_ne ha₁ ha₃ (x₁ := X) hY0
  have h2Q : (2 * m) • Point.some x y h =
      Point.some (W.addX X X (W.slope X X Y Y)) (W.addY X X Y (W.slope X X Y Y))
        (nonsingular_add hQ hQ fun hxy => hQY hxy.2) := by
    rw [hsmul, hmP, two_nsmul, Point.add_self_of_Y_ne hQY]
  set μ := W.slope X X Y Y with hμdef
  -- the coordinates of `2Q` in terms of `Q ± P`
  have hI2 := Ident.double_X (hQ_of ha₁ ha₃ hQ) hμ hY0
  suffices key : (μ ^ 2 - W.a₂ - X - X) * eds W x y (2 * m) ^ 2 =
      x * eds W x y (2 * m) ^ 2 - eds W x y (2 * m + 1) * eds W x y (2 * m - 1) ∧
      2 * (-(μ * ((μ ^ 2 - W.a₂ - X - X) - X) + Y)) * eds W x y (2 * m) ^ 3 =
        edsC W x y (2 * m) by
    refine ⟨fun h0 => absurd h0 (by rwa [hcast]), fun _ => ⟨_, _, _, h2Q, ?_, ?_⟩⟩
    · rw [hcast, addX_eq ha₁]; exact key.1
    · rw [hcast, addY_eq ha₁ ha₃]; exact key.2
  have hc : (x - x₂) * (2 * y) ^ 2 = W.Ψ₃.eval x := by linear_combination -hX₂
  -- abbreviations
  set E1 := eds W x y m with hE1
  set E2 := eds W x y (m + 1) with hE2
  set E0 := eds W x y (m - 1) with hE0
  set E3 := eds W x y (m + 2) with hE3
  set Em1 := eds W x y (m - 2) with hEm1
  set Em := eds W x y (2 * m) with hEm
  set Ep := eds W x y (2 * m + 1) with hEp
  set Emm := eds W x y (2 * m - 1) with hEmm
  set Ep2 := eds W x y (2 * m + 2) with hEp2
  set Em2 := eds W x y (2 * m - 2) with hEm2
  set C1 := edsC W x y m with hC1
  set C2 := edsC W x y (m + 1) with hC2
  set C0 := edsC W x y (m - 1) with hC0
  set Cm := edsC W x y (2 * m) with hCm
  by_cases hep : E2 = 0
  · -- `(m + 1) • P = 0`: `Q = −P`, `2Q = −2P`
    have hm1P : (m + 1) • Point.some x y h = 0 := g₃.1 hep
    have hQP0 : Point.some X Y hQ = -Point.some x y h := by
      rw [← hmP]; exact eq_neg_of_add_eq_zero_left (by rw [← smul_succ h]; exact hm1P)
    have hQP := hQP0
    rw [Point.neg_some] at hQP
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    rw [negY_eq ha₁ ha₃] at hYy
    have hmm : (m - 1) • Point.some x y h = -(2 • Point.some x y h) := by
      rw [smul_pred h (by omega), hmP, hQP0, two_nsmul, neg_add, sub_eq_add_neg]
    have hmm0 : (m - 1) • Point.some x y h ≠ 0 := by rw [hmm, neg_ne_zero]; exact h2P0
    have hem1 : E0 ≠ 0 := by
      intro h0; apply hmm0; apply g₁.1; exact h0
    obtain ⟨Xm, Ym, hQm, hmmP, hXm, hYm⟩ := g₁.2 hem1
    rw [hmmP, hn2P] at hmm
    obtain ⟨hXm', hYm'⟩ := Point.some.inj hmm
    -- the coordinates of `2Q`
    have h2Q' : (2 * m) • Point.some x y h = Point.some x₂ (W.negY x₂ y₂) h₂' := by
      rw [hsmul, hmP, hQP0, smul_neg, hn2P]
    rw [h2Q] at h2Q'
    obtain ⟨hxq, hyq⟩ := Point.some.inj h2Q'
    rw [addX_eq ha₁] at hxq
    rw [addY_eq ha₁ ha₃] at hyq
    rw [hyq, hxq, hny₂]
    -- the sequence
    rw [hep] at r_odd1 r_odd2 r_cm
    rw [hYy] at hY h3
    rw [hXm'] at hXm
    rw [hYm', hny₂] at hYm
    have hE3' : E0 ^ 2 * E3 = -(2 * y) ^ 2 * E1 ^ 3 := by
      linear_combination -r_cm - (2 * y) * hY
    have hEm1' : E1 * Em1 * (2 * y) ^ 2 = W.Ψ₃.eval x * E0 ^ 2 := by
      linear_combination (2 * y) ^ 2 * hXm + E0 ^ 2 * hc
    have hE : E3 * Em1 = -W.Ψ₃.eval x * E1 ^ 2 := by
      have hne : E1 * E0 ^ 2 * (2 * y) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hem (pow_ne_zero _ hem1)) (pow_ne_zero _ hb)
      have : (E3 * Em1 - -W.Ψ₃.eval x * E1 ^ 2) * (E1 * E0 ^ 2 * (2 * y) ^ 2) = 0 := by
        linear_combination E1 * Em1 * (2 * y) ^ 2 * hE3' + E1 ^ 3 * (-(2 * y) ^ 2) * hEm1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    constructor
    · rw [h3, r_odd1, r_odd2]
      linear_combination (-E1 ^ 8) * hc - E1 ^ 6 * hE
    · have hEp2' : Ep2 = 0 := by rw [r_p2, hep, zero_mul]
      have hEm2' : Em2 = -(2 * y₂) * E0 ^ 4 := by linear_combination r_m2 - E0 * hYm
      rw [hEp2', hEm2', r_odd1, r_odd2] at r_C
      have : (2 * -y₂ * Em ^ 3 - Cm) * (2 * y) = 0 := by
        rw [h3]
        linear_combination -r_C + 2 * y₂ * E1 ^ 6 * ((2 * y) ^ 2 * E1 ^ 3 - E0 ^ 2 * E3) * hE3'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  by_cases hem1 : E0 = 0
  · -- `(m − 1) • P = 0`: `Q = P`, `2Q = 2P`
    have hm1P : (m - 1) • Point.some x y h = 0 := g₁.1 hem1
    have hQP : Point.some X Y hQ = Point.some x y h := by
      rw [← hmP]
      have := hm1P
      rw [smul_pred h (by omega)] at this
      exact sub_eq_zero.mp this
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    have hpp : (m + 1) • Point.some x y h = 2 • Point.some x y h := by
      rw [smul_succ h, hmP, hQP, two_nsmul]
    obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
    rw [hpP, h2P] at hpp
    obtain ⟨hXp', hYp'⟩ := Point.some.inj hpp
    have h2Q' : (2 * m) • Point.some x y h = Point.some x₂ y₂ h₂ := by
      rw [hsmul, hmP, hQP, h2P]
    rw [h2Q] at h2Q'
    obtain ⟨hxq, hyq⟩ := Point.some.inj h2Q'
    rw [addX_eq ha₁] at hxq
    rw [addY_eq ha₁ ha₃] at hyq
    rw [hyq, hxq]
    rw [hem1] at r_odd1 r_odd2 r_cm
    rw [hYy] at hY h3
    rw [hXp'] at hXp
    rw [hYp'] at hYp
    have hEm1' : Em1 * E2 ^ 2 = -(2 * y) ^ 2 * E1 ^ 3 := by
      linear_combination r_cm + (2 * y) * hY
    have hE3' : E3 * E1 * (2 * y) ^ 2 = W.Ψ₃.eval x * E2 ^ 2 := by
      linear_combination (2 * y) ^ 2 * hXp + E2 ^ 2 * hc
    have hE : E3 * Em1 = -W.Ψ₃.eval x * E1 ^ 2 := by
      have hne : E1 * E2 ^ 2 * (2 * y) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hem (pow_ne_zero _ hep)) (pow_ne_zero _ hb)
      have : (E3 * Em1 - -W.Ψ₃.eval x * E1 ^ 2) * (E1 * E2 ^ 2 * (2 * y) ^ 2) = 0 := by
        linear_combination E3 * E1 * (2 * y) ^ 2 * hEm1' + E1 ^ 3 * (-(2 * y) ^ 2) * hE3'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
    constructor
    · rw [h3, r_odd1, r_odd2]
      linear_combination (-E1 ^ 8) * hc - E1 ^ 6 * hE
    · have hEm2' : Em2 = 0 := by rw [r_m2, hem1, zero_mul]
      have hEp2' : Ep2 = 2 * y₂ * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
      rw [hEp2', hEm2', r_odd1, r_odd2] at r_C
      have : (2 * y₂ * Em ^ 3 - Cm) * (2 * y) = 0 := by
        rw [h3]
        linear_combination -r_C + 2 * y₂ * E1 ^ 6 * ((2 * y) ^ 2 * E1 ^ 3 - Em1 * E2 ^ 2) * hEm1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  -- the generic case: `Q ≠ ±P`
  have hmm0 : (m - 1) • Point.some x y h ≠ 0 := by
    intro h0
    obtain ⟨X', Y', h', hh, -, -⟩ := g₁.2 hem1
    rw [hh] at h0
    exact Point.some_ne_zero h' h0
  have hpp0 : (m + 1) • Point.some x y h ≠ 0 := by
    intro h0
    obtain ⟨X', Y', h', hh, -, -⟩ := g₃.2 hep
    rw [hh] at h0
    exact Point.some_ne_zero h' h0
  have hXx : X ≠ x := X_ne_of_smul h (by omega) hmP hmm0 hpp0
  obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
  obtain ⟨Xm, Ym, hQm, hmmP, hXm, hYm⟩ := g₁.2 hem1
  have hpP' := hpP
  rw [smul_succ h, hmP, add_eq_of_X_ne h hQ hXx] at hpP'
  obtain ⟨hXp', hYp'⟩ := Point.some.inj hpP'
  have hmmP' := hmmP
  rw [smul_pred h (by omega), hmP, sub_eq_of_X_ne h hQ hXx] at hmmP'
  obtain ⟨hXm', hYm'⟩ := Point.some.inj hmmP'
  rw [addX_eq ha₁] at hXp' hXm'
  rw [addY_eq ha₁ ha₃] at hYp' hYm'
  have hp : W.slope X x Y y * (X - x) = Y - y := slope_mul_of_X_ne Y y hXx
  have hmn : W.slope X x Y (W.negY x y) * (X - x) = Y + y := slope_neg_mul ha₁ ha₃ hXx
  have hI5 := Ident.double_X_sub (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ h) hXx hp hmn hμ hY0
  have hI6 := Ident.double_Y_mul (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ h) hXx hp hmn hμ hY0
  rw [hYp', hYm', hXp', hXm'] at hI6
  rw [hXp', hXm'] at hI5
  have h1 : Ep = E1 ^ 2 * E2 ^ 2 * (X - Xp) := by
    linear_combination r_odd1 + E1 ^ 2 * hXp - E2 ^ 2 * hX
  have h2 : Emm = E1 ^ 2 * E0 ^ 2 * (Xm - X) := by
    linear_combination r_odd2 + E0 ^ 2 * hX - E1 ^ 2 * hXm
  have h4 : Ep2 = 2 * Yp * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
  have h5 : Em2 = 2 * Ym * E0 ^ 4 := by linear_combination r_m2 - E0 * hYm
  constructor
  · rw [h1, h2, h3]
    linear_combination (-E1 ^ 8) * hI5 +
      E1 ^ 4 * (X - Xp) * (Xm - X) * (E2 * E0 + E1 ^ 2 * (x - X)) * hX
  · rw [h1, h2, h4, h5] at r_C
    have : (2 * (-(μ * ((μ ^ 2 - W.a₂ - X - X) - X) + Y)) * Em ^ 3 - Cm) * (2 * y) = 0 := by
      rw [h3]
      linear_combination E1 ^ 12 * hI6 - r_C -
        E1 ^ 4 * (E1 ^ 2 * (x - X) + E0 * E2) * ((E1 ^ 2 * (x - X)) ^ 2 + (E0 * E2) ^ 2) *
          ((Xm - X) ^ 2 * (2 * Yp) - (X - Xp) ^ 2 * (2 * Ym)) * hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)

open scoped Classical in
/-- The odd step of the induction: `Good (2m + 1)` from `Good (m − 1)`, …, `Good (m + 2)`, for
`m ≥ 2`. -/
theorem good_odd (hy : y ≠ 0) (m : ℕ) (hm : 2 ≤ m) (g₁ : Good h (m - 1)) (g₂ : Good h m)
    (g₃ : Good h (m + 1)) (g₄ : Good h (m + 2)) : Good h (2 * m + 1) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hsmul : (2 * m + 1) • Point.some x y h =
      m • Point.some x y h + (m + 1) • Point.some x y h := by
    rw [← add_nsmul]; congr 1; omega
  have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  -- the induction hypotheses in canonical index form
  unfold Good at g₁ g₃ g₄ ⊢
  push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at g₁ g₃ g₄
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring, show (m : ℤ) + 1 - 1 = m by ring] at g₃
  rw [show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - 1 - 1 = m - 2 by ring] at g₁
  rw [show (m : ℤ) + 2 + 1 = m + 3 by ring, show (m : ℤ) + 2 - 1 = m + 1 by ring] at g₄
  rw [hcast, show 2 * (m : ℤ) + 1 + 1 = 2 * m + 2 by ring, show 2 * (m : ℤ) + 1 - 1 = 2 * m by ring]
  -- the recursions
  have r_c : eds W x y m * edsC W x y m = eds W x y (2 * m) := eds_mul_edsC W x y m
  have r_odd1 := eds_odd W x y m
  have r_odd2 := eds_two_mul_sub_one W x y m
  have r_C := edsC_two_mul_add_one W x y m
  have r_3 := eds_two_mul_add_three W x y m
  have r_p2 := eds_two_mul_add_two W x y m
  have r_cm := edsC_mul W x y m
  have r_cp := edsC_mul W x y (m + 1)
  rw [show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 - 1 = m by ring,
    show (m : ℤ) + 1 - 2 = m - 1 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r_cp
  -- abbreviations
  set E1 := eds W x y m with hE1
  set E2 := eds W x y (m + 1) with hE2
  set E0 := eds W x y (m - 1) with hE0
  set E3 := eds W x y (m + 2) with hE3
  set E4 := eds W x y (m + 3) with hE4
  set Em1 := eds W x y (m - 2) with hEm1
  set Em := eds W x y (2 * m) with hEm
  set Ep := eds W x y (2 * m + 1) with hEp
  set Emm := eds W x y (2 * m - 1) with hEmm
  set Ep2 := eds W x y (2 * m + 2) with hEp2
  set E2m3 := eds W x y (2 * m + 3) with hE2m3
  set C1 := edsC W x y m with hC1
  set C2 := edsC W x y (m + 1) with hC2
  set Cp := edsC W x y (2 * m + 1) with hCp
  -- case `eₘ = 0`: `Q = 0`, `(2m+1)P = (m+1)P = P`
  by_cases hem : E1 = 0
  · have hmP : m • Point.some x y h = 0 := g₂.1 hem
    have hpP : (m + 1) • Point.some x y h = Point.some x y h := by
      rw [smul_succ h, hmP, zero_add]
    have hmm : (m - 1) • Point.some x y h = -Point.some x y h := by
      rw [smul_pred h (by omega), hmP, zero_sub]
    have hem1 : E0 ≠ 0 := by
      intro h0
      have := g₁.1 h0
      rw [hmm, neg_eq_zero] at this
      exact Point.some_ne_zero h this
    have hep : E2 ≠ 0 := by
      intro h0
      have := g₃.1 h0
      rw [hpP] at this
      exact Point.some_ne_zero h this
    obtain ⟨Xp, Yp, hQp, hpP', hXp, hYp⟩ := g₃.2 hep
    rw [hpP] at hpP'
    obtain ⟨hXp', hYp'⟩ := Point.some.inj hpP'
    rw [hem] at r_odd1 r_odd2 r_c
    rw [← hYp'] at hYp
    have hEp' : Ep = -E0 * E2 ^ 3 := by rw [r_odd1]; ring
    have hEp0 : Ep ≠ 0 := by
      rw [hEp']; exact mul_ne_zero (neg_ne_zero.mpr hem1) (pow_ne_zero _ hep)
    refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨x, y, h, ?_, ?_, ?_⟩⟩
    · rw [hsmul, hmP, hpP, zero_add]
    · rw [← r_c]; ring
    · rw [hEp']
      have hEp2' : Ep2 = 2 * y * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
      have hEm' : Em = 0 := by rw [← r_c, zero_mul]
      rw [hEp2', hEm', r_odd2] at r_C
      have : (2 * y * (-E0 * E2 ^ 3) ^ 3 - Cp) * (2 * y) = 0 := by linear_combination -r_C
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  obtain ⟨X, Y, hQ, hmP, hX, hY⟩ := g₂.2 hem
  -- `e₂ₘ = 2Y eₘ⁴`
  have h3 : Em = 2 * Y * E1 ^ 4 := by linear_combination -r_c - E1 * hY
  -- case `eₘ₊₁ = 0`: `Q = −P`, `(2m+1)P = Q = −P`
  by_cases hep : E2 = 0
  · have hpP : (m + 1) • Point.some x y h = 0 := g₃.1 hep
    have hQP0 : Point.some X Y hQ = -Point.some x y h := by
      rw [← hmP]; exact eq_neg_of_add_eq_zero_left (by rw [← smul_succ h]; exact hpP)
    have hQP := hQP0
    rw [Point.neg_some] at hQP
    obtain ⟨hXx, hYy⟩ := Point.some.inj hQP
    rw [negY_eq ha₁ ha₃] at hYy
    have hp2 : (m + 2) • Point.some x y h = Point.some x y h := by
      rw [show m + 2 = m + 1 + 1 from rfl, smul_succ h, hpP, zero_add]
    have hep2 : E3 ≠ 0 := by
      intro h0
      have := g₄.1 h0
      rw [hp2] at this
      exact Point.some_ne_zero h this
    rw [hep] at r_odd1 r_3 r_p2
    rw [hYy] at h3
    have hEp' : Ep = E3 * E1 ^ 3 := by rw [r_odd1]; ring
    have hEp0 : Ep ≠ 0 := by rw [hEp']; exact mul_ne_zero hep2 (pow_ne_zero _ hem)
    refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨X, Y, hQ, ?_, ?_, ?_⟩⟩
    · rw [hsmul, hmP, hpP, add_zero]
    · rw [r_p2, hXx]; ring
    · rw [hEp', hYy]
      have hE2m3 : E2m3 = -E1 * E3 ^ 3 := by rw [r_3]; ring
      have hEp2' : Ep2 = 0 := by rw [r_p2, zero_mul]
      rw [hE2m3, hEp2', h3] at r_C
      have : (2 * -y * (E3 * E1 ^ 3) ^ 3 - Cp) * (2 * y) = 0 := by linear_combination -r_C
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
  obtain ⟨Xp, Yp, hQp, hpP, hXp, hYp⟩ := g₃.2 hep
  have h1 : Ep = E1 ^ 2 * E2 ^ 2 * (X - Xp) := by
    linear_combination r_odd1 + E1 ^ 2 * hXp - E2 ^ 2 * hX
  have h4 : Ep2 = 2 * Yp * E2 ^ 4 := by linear_combination r_p2 - E2 * hYp
  have hQQ : Point.some X Y hQ + Point.some Xp Yp hQp = (2 * m + 1) • Point.some x y h := by
    rw [hsmul, hmP, hpP]
  -- case `X = Xp`: `Q = −Q⁺`, `(2m+1)P = 0`
  by_cases hXX : X = Xp
  · refine ⟨fun _ => ?_, fun hne => absurd (by rw [h1, hXX, sub_self, mul_zero]) hne⟩
    rw [← hQQ]
    rcases (Point.X_eq_iff (h₁ := hQ) (h₂ := hQp)).mp hXX with h' | h'
    · exfalso
      have : Point.some x y h = 0 := by
        have := hpP
        rw [smul_succ h, hmP, h', add_eq_left] at this
        exact this
      exact Point.some_ne_zero h this
    · rw [h', neg_add_cancel]
  -- the generic case: `(2m+1)P = Q + Q⁺`
  have hEp0 : Ep ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hem) (pow_ne_zero _ hep)) (sub_ne_zero.mpr hXX)
  rw [Point.add_of_X_ne hXX] at hQQ
  -- `Q − Q⁺ = −P` and `Q⁺ − Q = P`
  have hsub : Point.some X Y hQ - Point.some Xp Yp hQp = -Point.some x y h := by
    rw [← hmP, ← hpP, smul_succ h]; abel
  rw [sub_eq_of_X_ne hQp hQ hXX, Point.neg_some] at hsub
  obtain ⟨hsx, -⟩ := Point.some.inj hsub
  have hsub' : Point.some Xp Yp hQp - Point.some X Y hQ = Point.some x y h := by
    rw [← hmP, ← hpP, smul_succ h]; abel
  rw [sub_eq_of_X_ne hQ hQp (Ne.symm hXX)] at hsub'
  obtain ⟨hsx', hsy'⟩ := Point.some.inj hsub'
  rw [addX_eq ha₁] at hsx hsx'
  rw [addY_eq ha₁ ha₃] at hsy'
  have hl : W.slope X Xp Y Yp * (X - Xp) = Y - Yp := slope_mul_of_X_ne Y Yp hXX
  have hn : W.slope Xp X Yp (W.negY X Y) * (Xp - X) = Yp + Y :=
    slope_neg_mul ha₁ ha₃ (Ne.symm hXX)
  have hn' : W.slope X Xp Y (W.negY Xp Yp) * (X - Xp) = Y + Yp := slope_neg_mul ha₁ ha₃ hXX
  have hL4 := Ident.odd_Y (hQ_of ha₁ ha₃ hQ) (hQ_of ha₁ ha₃ hQp) hl hn
  rw [hsy', hsx'] at hL4
  have hD := Ident.chord_diff (a₂ := W.a₂) hXX hl hn'
  rw [hsx] at hD
  -- the auxiliary identities `E2² e₂ₘ₋₁ = E1⁶ A`, `E1² e₂ₘ₊₃ = E2⁶ B`
  have hA : E2 ^ 2 * Emm = E1 ^ 6 * (4 * Y * y + (x - X) ^ 2 * (Xp - X)) := by
    have : (E2 ^ 2 * Emm - E1 ^ 6 * (4 * Y * y + (x - X) ^ 2 * (Xp - X))) * (E1 * E2 ^ 5) = 0 := by
      linear_combination (E1 * E2 ^ 7) * r_odd2 + (-E1 ^ 4 * E2 ^ 5) * r_cm
        - (2 * E1 ^ 4 * E2 ^ 5 * y) * hY + (-E0 ^ 2 * E1 ^ 3 * E2 ^ 5) * hXp
        + (E0 ^ 2 * E1 * E2 ^ 7 - E0 * E1 ^ 3 * E2 ^ 6 * X + E0 * E1 ^ 3 * E2 ^ 6 * Xp
          + E1 ^ 5 * E2 ^ 5 * X ^ 2 - E1 ^ 5 * E2 ^ 5 * X * Xp - E1 ^ 5 * E2 ^ 5 * X * x
          + E1 ^ 5 * E2 ^ 5 * Xp * x) * hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero hem (pow_ne_zero _ hep)))
  have hB : E1 ^ 2 * E2m3 = E2 ^ 6 * (4 * Yp * y + (x - Xp) ^ 2 * (Xp - X)) := by
    have : (E1 ^ 2 * E2m3 - E2 ^ 6 * (4 * Yp * y + (x - Xp) ^ 2 * (Xp - X))) *
        (E1 ^ 5 * E2) = 0 := by
      linear_combination (E1 ^ 7 * E2) * r_3 - (E1 ^ 5 * E2 ^ 4) * r_cp
        - (2 * E1 ^ 5 * E2 ^ 4 * y) * hYp + (E1 ^ 5 * E2 ^ 3 * E3 ^ 2) * hX
        + (-E1 ^ 7 * E2 * E3 ^ 2 - E1 ^ 6 * E2 ^ 3 * E3 * X + E1 ^ 6 * E2 ^ 3 * E3 * Xp
          + E1 ^ 5 * E2 ^ 5 * X * Xp - E1 ^ 5 * E2 ^ 5 * X * x - E1 ^ 5 * E2 ^ 5 * Xp ^ 2
          + E1 ^ 5 * E2 ^ 5 * Xp * x) * hXp
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (pow_ne_zero _ hem) hep))
  refine ⟨fun h0 => absurd h0 hEp0, fun _ => ⟨_, _, _, hQQ.symm, ?_, ?_⟩⟩
  · rw [addX_eq ha₁, h1, h4, h3]
    linear_combination (-E1 ^ 4 * E2 ^ 4) * hD
  · rw [addY_eq ha₁ ha₃, h1]
    rw [h3, h4] at r_C
    have hne : (2 * y * (E1 ^ 2 * E2 ^ 2)) ≠ 0 :=
      mul_ne_zero hb (mul_ne_zero (pow_ne_zero _ hem) (pow_ne_zero _ hep))
    have : (2 * (-(W.slope X Xp Y Yp * ((W.slope X Xp Y Yp ^ 2 - W.a₂ - X - Xp) - X) + Y)) *
        (E1 ^ 2 * E2 ^ 2 * (X - Xp)) ^ 3 - Cp) * (2 * y * (E1 ^ 2 * E2 ^ 2)) = 0 := by
      linear_combination E1 ^ 8 * E2 ^ 8 * hL4 - E1 ^ 2 * E2 ^ 2 * r_C
        - 4 * Y ^ 2 * E1 ^ 8 * E2 ^ 2 * hB + 4 * Yp ^ 2 * E1 ^ 2 * E2 ^ 8 * hA
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)

/- ### The `2`-torsion points and the main theorem -/

open scoped Classical in
omit ha₁ ha₃ [NeZero (2 : F)] in
/-- The odd terms of the auxiliary sequence with `b = 0` are nonzero when `c ≠ 0`. -/
theorem preNormEDS'_odd_ne_zero {c d : F} (hc : c ≠ 0) (k : ℕ) :
    preNormEDS' (0 : F) c d (2 * k + 1) ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | _ | j
  · simp
  · simpa using hc
  · rw [show 2 * (j + 2) + 1 = 2 * (j + 2) + 1 from rfl, preNormEDS'_odd]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [if_pos (even_two_mul i), if_pos (even_two_mul i)]
      have h1 := ih i (by omega)
      have h2 := ih (i + 1) (by omega)
      rw [show 2 * i + 1 = 2 * i + 1 from rfl] at h1
      rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring] at h2
      rw [show 2 * i + 1 = 2 * i + 1 from rfl, show 2 * i + 3 = 2 * i + 3 from rfl]
      simp only [mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact mul_ne_zero h1 (pow_ne_zero _ h2)
    · have hodd : ¬Even (2 * i + 1) := Nat.not_even_iff_odd.mpr ⟨i, rfl⟩
      rw [if_neg hodd, if_neg hodd]
      have h1 := ih (i + 1) (by omega)
      have h2 := ih (i + 2) (by omega)
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring] at h1
      rw [show 2 * (i + 2) + 1 = 2 * i + 1 + 4 by ring] at h2
      simp only [mul_one, mul_zero, sub_zero]
      exact mul_ne_zero h2 (pow_ne_zero _ h1)

open scoped Classical in
omit [NeZero (2 : F)] ha₁ ha₃ in
/-- The even terms of `eₙ` vanish at a `2`-torsion point. -/
theorem eds_eq_zero_of_even (hy : y = 0) {n : ℤ} (hn : Even n) : eds W x y n = 0 := by
  rw [eds, normEDS, if_pos hn, hy]; ring

open scoped Classical in
include h in
omit [NeZero (2 : F)] in
/-- `Ψ₃(x) ≠ 0` at a `2`-torsion point `(x, 0)`: `Ψ₃(x) = −f'(x)²` there. -/
theorem Ψ₃_ne_zero_of_y_eq_zero (hy : y = 0) : W.Ψ₃.eval x ≠ 0 := by
  have hf := hQ_of ha₁ ha₃ h
  rw [hy] at hf
  have hf' : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
    rcases h.2 with h' | h'
    · rw [evalEval_polynomialX, ha₁] at h'
      intro h0; apply h'; rw [h0]; ring
    · rw [evalEval_polynomialY, ha₁, ha₃, hy] at h'
      exact absurd (by ring) h'
  rw [Ψ₃_eval ha₁ ha₃]
  have : Ident.Ψ₃v W.a₂ W.a₄ W.a₆ x =
      (12 * x + 4 * W.a₂) * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) -
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
    unfold Ident.Ψ₃v; ring
  rw [this, ← hf, zero_pow two_ne_zero, mul_zero, zero_sub, neg_ne_zero]
  exact pow_ne_zero _ hf'

open scoped Classical in
include h in
omit [NeZero (2 : F)] in
/-- The odd terms of `eₙ` do not vanish at a `2`-torsion point. -/
theorem eds_ne_zero_of_odd (hy : y = 0) (k : ℕ) : eds W x y (2 * k + 1) ≠ 0 := by
  have hc := Ψ₃_ne_zero_of_y_eq_zero ha₁ ha₃ h hy
  have hodd : ¬Even (2 * (k : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  rw [eds, normEDS, if_neg hodd, mul_one, hy, mul_zero,
    show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, preNormEDS_ofNat]
  simpa using preNormEDS'_odd_ne_zero hc k

open scoped Classical in
omit [NeZero (2 : F)] in
/-- `Good n` for every `n` at a `2`-torsion point `(x, 0)`. -/
theorem good_of_y_eq_zero (hy : y = 0) (n : ℕ) : Good h n := by
  have h2P : 2 • Point.some x y h = 0 := by
    rw [two_nsmul, Point.add_self_of_Y_eq]
    rw [negY_eq ha₁ ha₃, hy, neg_zero]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine good_of_eq_zero h (eds_eq_zero_of_even hy ⟨k, by push_cast; ring⟩) ?_
    rw [mul_nsmul, h2P, smul_zero]
  · have hne := eds_ne_zero_of_odd ha₁ ha₃ h hy k
    refine ⟨fun h0 => absurd (by exact h0) hne, fun _ => ⟨x, y, h, ?_, ?_, ?_⟩⟩
    · rw [succ_nsmul, mul_nsmul, h2P, smul_zero, zero_add]
    · have e1 : eds W x y (((2 * k + 1 : ℕ) : ℤ) + 1) = 0 :=
        eds_eq_zero_of_even hy ⟨k + 1, by push_cast; ring⟩
      rw [e1, zero_mul, sub_zero]
    · rw [hy, edsC, complEDS₂, if_neg (Int.not_even_iff_odd.mpr ⟨k, by push_cast; ring⟩)]; ring

open scoped Classical in
/-- **The division polynomials describe the multiples of a point**: for every nonsingular point
`P = (x, y)` of `y² = x³ + a₂x² + a₄x + a₆` and every `n`, `eₙ = ψₙ(x, y) = 0` iff `nP = 0`, and
if `eₙ ≠ 0` then `nP = (Xₙ, Yₙ)` with `Xₙ eₙ² = x eₙ² − eₙ₊₁ eₙ₋₁` and `2Yₙ eₙ³ = cₙ`. -/
theorem good (n : ℕ) : Good h n := by
  by_cases hy : y = 0
  · exact good_of_y_eq_zero ha₁ ha₃ h hy n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | _ | _ | n
  · exact good_zero h
  · exact good_one h
  · exact good_two ha₁ ha₃ h hy
  · exact good_three ha₁ ha₃ h hy
  · rcases Nat.even_or_odd' (n + 4) with ⟨m, hm | hm⟩
    · rw [hm]
      exact good_even ha₁ ha₃ h hy m (by omega) (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega))
    · rw [hm]
      exact good_odd ha₁ ha₃ h hy m (by omega) (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega)) (ih _ (by omega))

open scoped Classical in
/-- `n • P = 0 ↔ ψₙ(P) = 0`. -/
theorem smul_eq_zero_iff_eds (n : ℕ) : n • Point.some x y h = 0 ↔ eds W x y n = 0 :=
  (good ha₁ ha₃ h n).smul_eq_zero_iff

end main

end Iut.Torsion

namespace Iut.Torsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial


variable {K : Type*} [Field K] [CharZero K] {W : Affine K} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)

/- ### The sequence `eₙ` and the univariate division polynomials -/

section univariate

include ha₁ ha₃

open scoped Classical in
omit [CharZero K] in
/-- `Ψ₂Sq(x) = 4 f(x)` for `a₁ = a₃ = 0`. -/
theorem Ψ₂Sq_eval (x : K) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp only [Ψ₂Sq, b₂, b₄, b₆, ha₁, ha₃, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

variable {x y : K} (h : W.Nonsingular x y)
include h

open scoped Classical in
omit [CharZero K] in
/-- `Ψ₂Sq(x) = (2y)²` at a point of the curve. -/
theorem Ψ₂Sq_eval_eq : W.Ψ₂Sq.eval x = (2 * y) ^ 2 := by
  rw [Ψ₂Sq_eval ha₁ ha₃, ← hQ_of ha₁ ha₃ h]; ring

open scoped Classical in
omit [CharZero K] in
/-- `preΨₙ(x)` is the auxiliary sequence of `eₙ`. -/
theorem preΨ_eval (n : ℤ) :
    (W.preΨ n).eval x = preNormEDS ((2 * y) ^ 4) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n := by
  rw [preΨ, ← coe_evalRingHom, map_preNormEDS, coe_evalRingHom, eval_pow, Ψ₂Sq_eval_eq ha₁ ha₃ h,
    ← pow_mul]

open scoped Classical in
omit [CharZero K] in
/-- `eₙ² = ΨSqₙ(x)`. -/
theorem eds_sq_eq (n : ℤ) : eds W x y n ^ 2 = (W.ΨSq n).eval x := by
  rw [eds, normEDS, ΨSq, eval_mul, eval_pow, preΨ_eval ha₁ ha₃ h, mul_pow, ite_pow, one_pow,
    apply_ite (eval x), eval_one, Ψ₂Sq_eval_eq ha₁ ha₃ h]

open scoped Classical in
omit [CharZero K] in
/-- `eₙ₊₁ eₙ₋₁ = preΨₙ₊₁(x) preΨₙ₋₁(x) · (Ψ₂Sq(x) if `n` is odd)`. -/
theorem eds_succ_mul_pred (n : ℤ) : eds W x y (n + 1) * eds W x y (n - 1) =
    (W.preΨ (n + 1) * W.preΨ (n - 1) * if Even n then 1 else W.Ψ₂Sq).eval x := by
  simp only [eds, normEDS, eval_mul, preΨ_eval ha₁ ha₃ h, apply_ite (eval x), eval_one,
    Ψ₂Sq_eval_eq ha₁ ha₃ h, Int.even_add_one, Int.even_sub_one]
  split_ifs <;> ring

open scoped Classical in
omit [CharZero K] in
/-- `Φₙ(x) = x ΨSqₙ(x) − eₙ₊₁ eₙ₋₁`. -/
theorem Φ_eval (n : ℤ) :
    (W.Φ n).eval x = x * (W.ΨSq n).eval x - eds W x y (n + 1) * eds W x y (n - 1) := by
  rw [WeierstrassCurve.Φ, eval_sub, eval_mul, eval_X, eds_succ_mul_pred ha₁ ha₃ h]

open scoped Classical in
/-- `n • P = 0 ↔ ΨSqₙ(x) = 0` for an affine point `P = (x, y)`. -/
theorem smul_eq_zero_iff_ΨSq (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [smul_eq_zero_iff_eds ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, pow_eq_zero_iff two_ne_zero]

open scoped Classical in
/-- If `ΨSqₙ(x) ≠ 0`, then `n • P = (X, Y)` is affine with `X ΨSqₙ(x) = Φₙ(x)`. -/
theorem smul_eq_of_ΨSq_ne_zero (n : ℕ) (hne : (W.ΨSq n).eval x ≠ 0) :
    ∃ (X Y : K) (hXY : W.Nonsingular X Y), n • Point.some x y h = Point.some X Y hXY ∧
      X * (W.ΨSq n).eval x = (W.Φ n).eval x := by
  have he : eds W x y n ≠ 0 := by
    intro h0; apply hne; rw [← eds_sq_eq ha₁ ha₃ h, h0]; ring
  obtain ⟨X, Y, hXY, hn, hX, -⟩ := (good ha₁ ha₃ h n).2 he
  refine ⟨X, Y, hXY, hn, ?_⟩
  rw [Φ_eval ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, hX]

end univariate
section count

variable [IsAlgClosed K] [W.IsElliptic]
include ha₁ ha₃

open scoped Classical in
omit [CharZero K] in
/-- Every `x₁` is the `x`-coordinate of a point of `W`. -/
theorem exists_point (x₁ : K) : ∃ y₁, W.Nonsingular x₁ y₁ := by
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)
    two_pos
  exact ⟨y₁, equation_iff_nonsingular.mp ((equation_iff₀ ha₁ ha₃ x₁ y₁).mpr hy₁)⟩

open scoped Classical in
/-- The polynomial `hₓ₀ = Φₙ − x₀ ΨSqₙ` whose roots are the `x`-coordinates of the points `P`
with `x(nP) = x₀`. -/
noncomputable def fibrePoly (W : Affine K) (n : ℕ) (x₀ : K) : K[X] :=
  W.Φ n - C x₀ * W.ΨSq n

open scoped Classical in
omit ha₁ ha₃ [IsAlgClosed K] [WeierstrassCurve.IsElliptic W] in
theorem natDegree_fibrePoly (n : ℕ) (hn : n ≠ 0) (x₀ : K) :
    (fibrePoly W n x₀).natDegree = n ^ 2 := by
  have hn' : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast hn
  rw [fibrePoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_Φ, Int.natAbs_natCast]
  rw [natDegree_Φ, Int.natAbs_natCast]
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  rw [W.natDegree_ΨSq hn', Int.natAbs_natCast]
  have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
  omega

open scoped Classical in
omit ha₁ ha₃ [IsAlgClosed K] [WeierstrassCurve.IsElliptic W] in
theorem fibrePoly_ne_zero (n : ℕ) (hn : n ≠ 0) (x₀ : K) : fibrePoly W n x₀ ≠ 0 := by
  intro h0
  have := natDegree_fibrePoly (W := W) n hn x₀
  rw [h0, natDegree_zero] at this
  exact hn (pow_eq_zero_iff two_ne_zero |>.mp this.symm)

open scoped Classical in
omit ha₁ ha₃ [CharZero K] [IsAlgClosed K] [WeierstrassCurve.IsElliptic W] in
theorem eval_fibrePoly (n : ℕ) (x₀ x₁ : K) :
    (fibrePoly W n x₀).eval x₁ = (W.Φ n).eval x₁ - x₀ * (W.ΨSq n).eval x₁ := by
  rw [fibrePoly, eval_sub, eval_mul, eval_C]

open scoped Classical in
/-- `Φₙ` and `ΨSqₙ` have no common root: a common root `x₁` would give a point `P` with
`nP = 0` and `(n+1)P = 0` or `(n−1)P = 0`. -/
theorem ΨSq_ne_zero_of_Φ_eq_zero (n : ℕ) (hn : n ≠ 0) {x₁ : K} (hΦ : (W.Φ n).eval x₁ = 0) :
    (W.ΨSq n).eval x₁ ≠ 0 := by
  intro hΨ
  obtain ⟨y₁, h₁⟩ := exists_point ha₁ ha₃ x₁
  have hnP : n • Point.some x₁ y₁ h₁ = 0 := (smul_eq_zero_iff_ΨSq ha₁ ha₃ h₁ n).mpr hΨ
  rw [Φ_eval ha₁ ha₃ h₁, hΨ, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hΦ
  rcases hΦ with h0 | h0
  · have : (n + 1) • Point.some x₁ y₁ h₁ = 0 :=
      (smul_eq_zero_iff_eds ha₁ ha₃ h₁ (n + 1)).mpr (by push_cast; exact h0)
    rw [succ_nsmul, hnP, zero_add] at this
    exact Point.some_ne_zero h₁ this
  · have : (n - 1) • Point.some x₁ y₁ h₁ = 0 :=
      (smul_eq_zero_iff_eds ha₁ ha₃ h₁ (n - 1)).mpr
        (by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]; exact h0)
    rw [smul_pred h₁ (Nat.one_le_iff_ne_zero.mpr hn), hnP, zero_sub, neg_eq_zero] at this
    exact Point.some_ne_zero h₁ this

open scoped Classical in
/-- A root of `hₓ₀` is not a root of `ΨSqₙ`. -/
theorem ΨSq_ne_zero_of_root (n : ℕ) (hn : n ≠ 0) {x₀ x₁ : K}
    (hr : (fibrePoly W n x₀).IsRoot x₁) : (W.ΨSq n).eval x₁ ≠ 0 := by
  intro hΨ
  refine ΨSq_ne_zero_of_Φ_eq_zero ha₁ ha₃ n hn ?_ hΨ
  rw [IsRoot, eval_fibrePoly, hΨ] at hr
  linear_combination hr

end count
end Iut.Torsion

namespace Iut.Anabelian

open WeierstrassCurve

noncomputable section

section Coordinates

variable {k : Type*} [Field k] (C : VariableChange k) (W : WeierstrassCurve k)

open scoped Classical in
/-- The `X`-coordinate in the model `C • W` of a point with `x`-coordinate `x`. -/
def vcX (x : k) : k := (x - C.r) / (C.u : k) ^ 2

open scoped Classical in
/-- The `Y`-coordinate in the model `C • W` of the point `(x, y)`. -/
def vcY (x y : k) : k := (y - C.t - C.s * (x - C.r)) / (C.u : k) ^ 3

open scoped Classical in
lemma u_ne_zero : (C.u : k) ≠ 0 := C.u.ne_zero

open scoped Classical in
lemma vcX_injective : Function.Injective (vcX C) := by
  intro a b h
  unfold vcX at h
  rw [div_left_inj' (pow_ne_zero _ (u_ne_zero C))] at h
  linear_combination h

open scoped Classical in
lemma vcY_inj (x y y' : k) : vcY C x y = vcY C x y' ↔ y = y' := by
  unfold vcY
  rw [div_left_inj' (pow_ne_zero _ (u_ne_zero C))]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]

open scoped Classical in
/-- `x = u²X' + r` recovers `x` from `X'`. -/
lemma vcX_of (x' : k) : vcX C ((C.u : k) ^ 2 * x' + C.r) = x' := by
  unfold vcX
  field_simp
  ring

open scoped Classical in
/-- `y = u³Y' + u²sX' + t` recovers `y` from `(X', Y')`. -/
lemma vcY_of (x' y' : k) :
    vcY C ((C.u : k) ^ 2 * x' + C.r)
      ((C.u : k) ^ 3 * y' + (C.u : k) ^ 2 * C.s * x' + C.t) = y' := by
  unfold vcY
  field_simp
  ring

open scoped Classical in
/-- The coefficients of `C • W`, in terms of the inverse of the unit `u`. -/
lemma variableChange_coeffs :
    (C • W).a₁ = (C.u : k)⁻¹ * (W.a₁ + 2 * C.s) ∧
    (C • W).a₂ = (C.u : k)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ∧
    (C • W).a₃ = (C.u : k)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) ∧
    (C • W).a₄ = (C.u : k)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁
      + 3 * C.r ^ 2 - 2 * C.s * C.t) ∧
    (C • W).a₆ = (C.u : k)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃
      - C.t ^ 2 - C.r * C.t * W.a₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_inv_eq_inv_val]

open scoped Classical in
/-- The Weierstrass polynomial of `C • W` at the transformed point. -/
lemma evalEval_polynomial_vc (x y : k) :
    (C • W).toAffine.polynomial.evalEval (vcX C x) (vcY C x y) =
      (C.u : k)⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial, h₁, h₂, h₃, h₄, h₆]
  unfold vcX vcY
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- The equation of `W` at `(x, y)` is the equation of `C • W` at the transformed point. -/
lemma equation_vc (x y : k) :
    W.toAffine.Equation x y ↔ (C • W).toAffine.Equation (vcX C x) (vcY C x y) := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_vc, mul_eq_zero, or_iff_right]
  exact pow_ne_zero _ (inv_ne_zero (u_ne_zero C))

open scoped Classical in
/-- The partial derivative in `X` transforms as `∂_X' = u⁻⁴(∂_x + s ∂_y)`. -/
lemma polynomialX_vc (x y : k) :
    (C • W).toAffine.polynomialX.evalEval (vcX C x) (vcY C x y) =
      (C.u : k)⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY,
    h₁, h₂, h₄]
  unfold vcX vcY
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- The partial derivative in `Y` transforms as `∂_Y' = u⁻³ ∂_y`. -/
lemma polynomialY_vc (x y : k) :
    (C • W).toAffine.polynomialY.evalEval (vcX C x) (vcY C x y) =
      (C.u : k)⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY, h₁, h₃]
  unfold vcX vcY
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- Nonsingularity of `W` at `(x, y)` is nonsingularity of `C • W` at the transformed point. -/
lemma nonsingular_vc (x y : k) :
    W.toAffine.Nonsingular x y ↔ (C • W).toAffine.Nonsingular (vcX C x) (vcY C x y) := by
  rw [Affine.Nonsingular, Affine.Nonsingular, ← equation_vc, polynomialX_vc, polynomialY_vc]
  have hu4 : (C.u : k)⁻¹ ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (u_ne_zero C))
  have hu3 : (C.u : k)⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero (u_ne_zero C))
  simp only [ne_eq, mul_eq_zero, hu4, hu3, false_or]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (h | h)
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact h (by linear_combination hc.1 - C.s * hc.2)
    · exact Or.inr h
  · rintro (h | h)
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact h (by linear_combination hc.1 + C.s * hc.2)
    · exact Or.inr h

open scoped Classical in
/-- Negation commutes with the transformation of coordinates. -/
lemma vcY_negY (x y : k) :
    vcY C x (W.toAffine.negY x y) = (C • W).toAffine.negY (vcX C x) (vcY C x y) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  unfold Affine.negY
  rw [h₁, h₃]
  unfold vcX vcY
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- The `X`-coordinate of a sum transforms compatibly, the slope transforming as
`ℓ ↦ (ℓ - s)/u`. -/
lemma vcX_addX (x₁ x₂ ℓ : k) :
    vcX C (W.toAffine.addX x₁ x₂ ℓ) =
      (C • W).toAffine.addX (vcX C x₁) (vcX C x₂) ((ℓ - C.s) / (C.u : k)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  unfold Affine.addX
  rw [h₁, h₂]
  unfold vcX
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- The `Y`-coordinate of a sum transforms compatibly. -/
lemma vcY_addY (x₁ x₂ y₁ ℓ : k) :
    vcY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) =
      (C • W).toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((ℓ - C.s) / (C.u : k)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variableChange_coeffs C W
  unfold Affine.addY Affine.negAddY Affine.negY Affine.addX
  rw [h₁, h₂, h₃]
  unfold vcX vcY
  have hu := u_ne_zero C
  field_simp
  ring

open scoped Classical in
/-- The slope of the line through two points transforms as `ℓ ↦ (ℓ - s)/u`. -/
lemma slope_vc {x₁ x₂ y₁ y₂ : k} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) / (C.u : k) := by
  obtain ⟨h₁', h₂', h₃', h₄', h₆'⟩ := variableChange_coeffs C W
  have hu := u_ne_zero C
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      rw [sub_ne_zero]
      rcases Affine.Y_eq_of_X_eq h₁ h₂ rfl with h | h
      · rw [← h] at hy
        exact hy
      · exact absurd h hy
    have hy' : vcY C x₁ y₁ ≠ (C • W).toAffine.negY (vcX C x₁) (vcY C x₁ y₂) := by
      rw [← vcY_negY, Ne, vcY_inj]
      exact hy
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy', ← vcY_negY]
    have hN' : 3 * vcX C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * vcX C x₁ + (C • W).toAffine.a₄
        - (C • W).toAffine.a₁ * vcY C x₁ y₁ =
        (C.u : k)⁻¹ ^ 4 * ((3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄
          - W.toAffine.a₁ * y₁) - C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      rw [h₁', h₂', h₄']
      unfold vcX vcY Affine.negY
      field_simp
      ring
    have hD' : vcY C x₁ y₁ - vcY C x₁ (W.toAffine.negY x₁ y₁) =
        (C.u : k)⁻¹ ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      unfold vcY
      field_simp
      ring
    rw [hN', hD']
    generalize y₁ - W.toAffine.negY x₁ y₁ = D at hd ⊢
    field_simp
  · have hx' : vcX C x₁ ≠ vcX C x₂ := fun h => hx (vcX_injective C h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hnum : vcY C x₁ y₁ - vcY C x₂ y₂ =
        (C.u : k)⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      unfold vcY
      field_simp
      ring
    have hden : vcX C x₁ - vcX C x₂ = (C.u : k)⁻¹ ^ 2 * (x₁ - x₂) := by
      unfold vcX
      field_simp
      ring
    rw [hnum, hden]
    generalize x₁ - x₂ = D at hd ⊢
    field_simp

end Coordinates

/- ## The isomorphism on points -/

section Points

variable {k : Type*} [Field k] (C : VariableChange k) (W : WeierstrassCurve k)

open scoped Classical in
/-- The point of `C • W` corresponding to a point of `W`. -/
def vcPoint : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (vcX C x) (vcY C x y) ((nonsingular_vc C W x y).mp h)

open scoped Classical in
/-- Two affine points with the same coordinates are equal. -/
lemma some_ext {W : WeierstrassCurve k} {x y x' y' : k} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

open scoped Classical in
@[simp] lemma vcPoint_zero : vcPoint C W 0 = 0 := rfl

open scoped Classical in
lemma vcPoint_some {x y : k} (h : W.toAffine.Nonsingular x y) :
    vcPoint C W (.some x y h) = .some (vcX C x) (vcY C x y) ((nonsingular_vc C W x y).mp h) := rfl

open scoped Classical in
lemma vcPoint_neg (P : W.toAffine.Point) : vcPoint C W (-P) = -vcPoint C W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some, vcPoint_some, vcPoint_some, Affine.Point.neg_some]
    exact some_ext rfl (vcY_negY C W x y)

open scoped Classical in
lemma vcPoint_add (P Q : W.toAffine.Point) :
    vcPoint C W (P + Q) = vcPoint C W P + vcPoint C W Q := by
  cases P with
  | zero =>
    change vcPoint C W (0 + Q) = 0 + vcPoint C W Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change vcPoint C W (_ + 0) = _ + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, vcPoint_some, vcPoint_some,
          Affine.Point.add_of_Y_eq (congrArg (vcX C) hxy.1)]
        · rfl
        · rw [hxy.2, hxy.1, vcY_negY]
      · have hxy' : ¬(vcX C x₁ = vcX C x₂ ∧
            vcY C x₁ y₁ = (C • W).toAffine.negY (vcX C x₂) (vcY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          have hx' := vcX_injective C hx
          subst hx'
          rw [← vcY_negY, vcY_inj] at hy
          exact hxy ⟨rfl, hy⟩
        rw [Affine.Point.add_some hxy, vcPoint_some, vcPoint_some, vcPoint_some,
          Affine.Point.add_some hxy']
        exact some_ext (by rw [vcX_addX, slope_vc C W h₁.1 h₂.1 hxy])
          (by rw [vcY_addY, slope_vc C W h₁.1 h₂.1 hxy])

open scoped Classical in
/-- The additive homomorphism `W(k) → (C • W)(k)`. -/
def vcHom : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := vcPoint C W
  map_zero' := rfl
  map_add' := vcPoint_add C W

open scoped Classical in
@[simp] lemma vcHom_apply (P : W.toAffine.Point) : vcHom C W P = vcPoint C W P := rfl

open scoped Classical in
lemma vcPoint_injective : Function.Injective (vcPoint C W) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      rw [vcPoint_some] at h
      change Affine.Point.zero = _ at h
      cases h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [vcPoint_some] at h
      change _ = Affine.Point.zero at h
      cases h
    | some x₂ y₂ h₂ =>
      rw [vcPoint_some, vcPoint_some, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      have hx' := vcX_injective C hx
      subst hx'
      rw [vcY_inj] at hy
      subst hy
      rfl

open scoped Classical in
lemma vcPoint_surjective : Function.Surjective (vcPoint C W) := by
  intro P'
  cases P' with
  | zero => exact ⟨0, rfl⟩
  | some x' y' h' =>
    have hx := vcX_of C x'
    have hy := vcY_of C x' y'
    have hns : W.toAffine.Nonsingular ((C.u : k) ^ 2 * x' + C.r)
        ((C.u : k) ^ 3 * y' + (C.u : k) ^ 2 * C.s * x' + C.t) := by
      rw [nonsingular_vc C W, hx, hy]
      exact h'
    exact ⟨.some _ _ hns, some_ext hx hy⟩

open scoped Classical in
/-- **The additive isomorphism `W(k) ≃+ (C • W)(k)`** induced by a change of variables. -/
def vcEquiv : W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  AddEquiv.ofBijective (vcHom C W) ⟨vcPoint_injective C W, vcPoint_surjective C W⟩

end Points
end
end Iut.Anabelian

namespace Iut.IntegralTorsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K]

/- ### Completing the square -/

section CompleteSquare

variable (W : WeierstrassCurve K)

/-- The change of variables `(u, r, s, t) = (1, 0, −a₁/2, −a₃/2)`, `y ↦ y − (a₁x + a₃)/2`,
bringing `W` to the form `y² = x³ + a₂'x² + a₄'x + a₆'`. -/
def completeSquare : VariableChange K := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩

lemma completeSquare_a₁ [NeZero (2 : K)] : (completeSquare W • W).a₁ = 0 := by
  rw [variableChange_a₁]
  simp only [completeSquare, inv_one, Units.val_one, one_mul]
  field_simp
  ring

lemma completeSquare_a₃ [NeZero (2 : K)] : (completeSquare W • W).a₃ = 0 := by
  rw [variableChange_a₃]
  simp only [completeSquare, inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
  field_simp
  ring

end CompleteSquare
end Iut.IntegralTorsion
namespace Iut.Torsion

open WeierstrassCurve WeierstrassCurve.Affine Polynomial


variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

open scoped Classical in
/-- Surjectivity of `[n]` for a model `y² = x³ + a₂x² + a₄x + a₆`. -/
theorem nsmul_surjective_of_a₁_a₃ {W : Affine K} [W.IsElliptic] (ha₁ : W.a₁ = 0)
    (ha₃ : W.a₃ = 0) (n : ℕ) (hn : n ≠ 0) (Q : W.Point) : ∃ R : W.Point, n • R = Q := by
  rcases Q with _ | ⟨x₀, y₀, hQ⟩
  · exact ⟨0, smul_zero _⟩
  have hdeg : (fibrePoly W n x₀).degree ≠ 0 := by
    rw [degree_eq_natDegree (fibrePoly_ne_zero n hn x₀), natDegree_fibrePoly n hn x₀]
    exact_mod_cast (pow_pos (Nat.pos_of_ne_zero hn) 2).ne'
  obtain ⟨x₁, hx₁⟩ := IsAlgClosed.exists_root _ hdeg
  obtain ⟨y₁, h₁⟩ := exists_point ha₁ ha₃ x₁
  have hne := ΨSq_ne_zero_of_root ha₁ ha₃ n hn hx₁
  obtain ⟨X, Y, hXY, hnP, hX⟩ := smul_eq_of_ΨSq_ne_zero ha₁ ha₃ h₁ n hne
  have hXx : X = x₀ := by
    rw [IsRoot, eval_fibrePoly, ← hX] at hx₁
    exact mul_right_cancel₀ hne (by linear_combination hx₁)
  subst hXx
  have hY : Y = y₀ ∨ Y = -y₀ := by
    have e1 := (equation_iff₀ ha₁ ha₃ X Y).mp hXY.1
    have e2 := (equation_iff₀ ha₁ ha₃ X y₀).mp hQ.1
    have : (Y - y₀) * (Y + y₀) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hY with rfl | rfl
  · exact ⟨_, hnP⟩
  · refine ⟨-Point.some x₁ y₁ h₁, ?_⟩
    rw [smul_neg, hnP, Point.neg_some]
    congr 1
    rw [negY_eq ha₁ ha₃, neg_neg]

open scoped Classical in
/-- **Divisibility**: over an algebraically closed field of characteristic `0`, the
multiplication by `n ≠ 0` is surjective on the points of an elliptic curve. -/
theorem nsmul_surjective (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0)
    (Q : W.toAffine.Point) : ∃ R : W.toAffine.Point, n • R = Q := by
  let C := IntegralTorsion.completeSquare W
  obtain ⟨R', hR'⟩ := nsmul_surjective_of_a₁_a₃ (W := (C • W).toAffine)
    (IntegralTorsion.completeSquare_a₁ W) (IntegralTorsion.completeSquare_a₃ W) n hn
    (Anabelian.vcEquiv C W Q)
  refine ⟨(Anabelian.vcEquiv C W).symm R', ?_⟩
  apply (Anabelian.vcEquiv C W).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, hR']

end Iut.Torsion

section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

end BSDResearch.ShaBridge
end

section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField

open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩


end
end BSDResearch
end

open ContinuousCohomology TopRep ContRepresentation WeierstrassCurve
open BSDResearch.ShaBridge
open scoped Classical

namespace KummerLift

/-- The homogeneous zero-cochain associated to a geometric point. -/
noncomputable def orbit (E : Affine ℚ) (a : E.galoisRepresentation) :
    (homogeneousCochains E.galoisRepresentation).X 0 := by
  let A := E.galoisRepresentation
  have hor : IsLocallyConstant (fun g ↦ A.ρ g a) :=
    BSDResearch.geometricOrbit_locallyConstant (E := E) a
  let f : C(Field.absoluteGaloisGroup ℚ, A) :=
    ⟨fun g ↦ A.ρ g a, hor.continuous⟩
  refine ⟨f, ?_⟩
  intro g
  ext x
  change A.ρ g (A.ρ (g⁻¹ * x) a) = A.ρ x a
  calc
    _ = A.ρ (g * (g⁻¹ * x)) a := by rw [map_mul A.ρ g (g⁻¹ * x)]; rfl
    _ = _ := by rw [mul_inv_cancel_left]

theorem lift (E : Affine ℚ) (n : ℕ)
    (divide : ∀ a : E.galoisRepresentation, ∃ q : E.galoisRepresentation, n • q = a)
    (x : E.tateShafarevich) (hx : n • x = 0) :
    ∃ z : cocycles E.galoisRepresentation 1, n • z = 0 ∧ π E.galoisRepresentation 1 z = x.val := by
  let A := E.galoisRepresentation
  let K := homogeneousCochains A
  obtain ⟨c, hc⟩ := homologyπ_surjective K 0 x.val
  have hnc : K.homologyπ 1 (n • c) = 0 := by
    rw [map_nsmul, hc]
    exact congrArg Subtype.val hx
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero K 0 (n • c) hnc
  obtain ⟨q, hq⟩ := divide (b.1 1)
  have hco : n • orbit E q = b := by
    apply Subtype.ext
    ext g
    have he := DFunLike.congr_fun (b.2 g) g
    change A.ρ g (b.1 (g⁻¹ * g)) = b.1 g at he
    rw [inv_mul_cancel] at he
    change n • A.ρ g q = b.1 g
    rw [← map_nsmul, hq, he]
  refine ⟨c - K.toCycles 0 1 (orbit E q), ?_, ?_⟩
  · rw [nsmul_sub, ← map_nsmul, hco, hb, sub_self]
  · change K.homologyπ 1 (_ - _) = _
    rw [map_sub, homologyπ_toCycles, sub_zero, hc]

end KummerLift

open scoped Classical in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro E _ p hp x hx
  let W := E.baseChange (AlgebraicClosure ℚ)
  letI : W.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  exact KummerLift.lift E p (Iut.Torsion.nsmul_surjective W p hp.ne_zero) x hx
