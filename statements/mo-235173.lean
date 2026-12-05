import Mathlib

/-!
# MO 235173: field of definition of a point in `[p]⁻¹ E(K)`

Source: https://mathoverflow.net/questions/235173
Credit: @antonumias24-tech

The question. Let `E` be an ordinary elliptic curve over a non-perfect field `K` of characteristic
`p`, and let `P ∈ E(K)` with `P ∉ [p] E(K)`. If `[p^m] P_m = P`, is the inseparable degree
`[K(P_m) : K]_i` at least `p^m`? After a comment of Lubin (points with coordinates in the prime field
have their `p`-division points in separable extensions), the asker restricts to points `P` whose
coordinates are not contained in the image `K^p` of the Frobenius of `K`. We state that refined
question.

Translation choices.
* `E` is given by a Weierstrass curve `W` over `K` with `W.IsElliptic`; points are taken over an
  algebraic closure `L` of `K`, as points of the base change `W.baseChange L` in affine coordinates.
  A point of `E(K)` is the point at infinity or a point of `E(L)` with both coordinates in (the image
  of) `K`; `[n] Q` is `n • Q` in the group of points.
* Ordinary: `E` has a non-zero `p`-torsion point over `L` (in characteristic `p` this characterises
  ordinary curves, since supersingular curves have no non-zero `p`-torsion point over `L`).
* `P` is an affine point `(a, b)` with `a, b ∈ K` (`P` is not the point at infinity, which lies in
  `[p] E(K)`). "The coordinates of `P` are not contained in `K^p`" is read as: `a` and `b` are not
  both `p`-th powers in `K`.
* `P_m` is any point of `E(L)` with `p^m • P_m = P`, for `m ≥ 1`. It is not the point at infinity
  since `P` is not, so `P_m = (x, y)`, and `K(P_m)` is `IntermediateField.adjoin K {x, y}`, a finite
  extension of `K`. Its inseparable degree `[K(P_m) : K]_i` is `Field.finInsepDegree`.
* `main` states the expected answer of the refined question: the inseparable degree is at least
  `p^m`. It transcribes the question as asked; it is not a claim that the answer is yes.
-/

namespace OMA.S_mo_235173

open WeierstrassCurve
open scoped Classical

/-- The points of `W` over an algebraic closure of `K`. -/
abbrev PointBar {K : Type*} [Field K] (W : WeierstrassCurve K) : Type _ :=
  (W.baseChange (AlgebraicClosure K)).toAffine.Point

/-- A point of `W` over the algebraic closure is `K`-rational: it is the point at infinity, or both
of its coordinates lie in `K`. -/
def IsRational {K : Type*} [Field K] (W : WeierstrassCurve K) (Q : PointBar W) : Prop :=
  Q = 0 ∨ ∃ (x y : K) (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular
    (algebraMap K (AlgebraicClosure K) x) (algebraMap K (AlgebraicClosure K) y)), Q = .some _ _ h

/-- The refined question of MO 235173: for an ordinary elliptic curve over a non-perfect field of
characteristic `p`, a `K`-point `P ∉ [p] E(K)` whose coordinates are not both `p`-th powers, and a
point `P_m` with `[p^m] P_m = P`, the inseparable degree of `K(P_m)/K` is at least `p^m`. -/
theorem main : ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p], ¬ PerfectField K →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic],
    (∃ T : PointBar W, T ≠ 0 ∧ p • T = 0) →
    ∀ (a b : K) (hP : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)),
    (¬ ∃ R : PointBar W, IsRational W R ∧ p • R = .some _ _ hP) →
    ¬ ((∃ c : K, c ^ p = a) ∧ ∃ d : K, d ^ p = b) →
    ∀ m : ℕ, 1 ≤ m → ∀ (x y : AlgebraicClosure K)
      (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y),
    p ^ m • (Affine.Point.some x y h : PointBar W) = .some _ _ hP →
    p ^ m ≤ Field.finInsepDegree K (IntermediateField.adjoin K {x, y}) := by
  sorry

end OMA.S_mo_235173
