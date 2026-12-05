import Mathlib

/-!
# The mod-37 reduction of the genus 2 model of X₁(13) has 23 points

Source: https://arxiv.org/abs/2106.11141 (Jeremy Rouse, Andrew V. Sutherland, David Zureick-Brown,
ℓ-adic images of Galois for elliptic curves over ℚ, Section 4 (Counting 𝔽_q-points on X_H),
Example for the group H with label 13.168.2.1)

> This agrees with the fact that there are 23 rational points on the mod-37 reduction of the
> genus 2 curve y^2+(x^3+x+1)y=x^5+x^4, which is a ℤ[1/13]-model for X_H=X_1(13).

What is stated: the point count claimed in this sentence, namely that the smooth projective model
of the genus 2 curve y² + (x³ + x + 1) y = x⁵ + x⁴ over 𝔽₃₇ has exactly 23 𝔽₃₇-rational points
(21 affine points and 2 points at infinity). The identification with X₁(13) is not stated here.

Conventions: 𝔽₃₇ is `ZMod 37`. The smooth projective model of a genus 2 curve
y² + h(x) y = f(x) with deg h ≤ 3, deg f ≤ 6 lives in the weighted projective plane ℙ(1,3,1)
(weights of X, Y, Z), with equation Y² + H(X,Z) Y = F(X,Z), where H and F are h and f homogenized
to degrees 3 and 6; here this is `eqn X Y Z`. Every 𝔽₃₇-point has a unique representative either
with Z = 1 (the affine points, `affinePts`) or with Z = 0 and X = 1 (the points at infinity,
`infinityPts`): a point with Z = X = 0 would force Y = 0. So the number of 𝔽₃₇-rational points is
`affinePts.card + infinityPts.card`.
-/

namespace OMA.S_arxiv_2106_11141

/-- The homogenized equation in ℙ(1,3,1):
Y² + (X³ + X Z² + Z³) Y = X⁵ Z + X⁴ Z². -/
def eqn (X Y Z : ZMod 37) : Prop :=
  Y ^ 2 + (X ^ 3 + X * Z ^ 2 + Z ^ 3) * Y = X ^ 5 * Z + X ^ 4 * Z ^ 2

instance (X Y Z : ZMod 37) : Decidable (eqn X Y Z) := by
  unfold eqn; infer_instance

/-- Affine points (X : Y : 1), i.e. solutions (x, y) of y² + (x³ + x + 1) y = x⁵ + x⁴. -/
def affinePts : Finset (ZMod 37 × ZMod 37) :=
  Finset.univ.filter fun p => eqn p.1 p.2 1

/-- Points at infinity (1 : Y : 0). -/
def infinityPts : Finset (ZMod 37) :=
  Finset.univ.filter fun Y => eqn 1 Y 0

theorem main : affinePts.card + infinityPts.card = 23 := by
  sorry

end OMA.S_arxiv_2106_11141
