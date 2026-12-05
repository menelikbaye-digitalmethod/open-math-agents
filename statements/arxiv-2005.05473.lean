import Mathlib

/-!
Question 1.1 in the rational-function formulation of Example 1.2,
https://arxiv.org/abs/2005.05473. A point T of order N generates the cyclic
subgroup; its points are the multiples indexed by Fin N.

A function of divisor N[P]-N[O] is regular away from O, so it belongs to the
affine coordinate ring of the Weierstrass model. Its principal ideal there
is the Nth power of the maximal ideal of P. For P=O it generates the unit
ideal. Conversely these ideal equalities give all affine orders, and the
degree-zero condition on a principal divisor determines the order at O.
-/

namespace OMA.S_arxiv_2005_05473

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable def pointIdeal {K : Type} [Field K] {W : Affine K} : W.Point → Ideal W.CoordinateRing
  | .zero => ⊤
  | .some x y _ => CoordinateRing.XYIdeal W x (Polynomial.C y)

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K] (W : Affine K)
    [W.IsElliptic] (N : ℕ), Odd N → (N : K) ≠ 0 → ∀ T : W.Point, addOrderOf T = N →
    ∀ s : Fin N → W.CoordinateRing, (∀ i, Ideal.span {s i} = pointIdeal (i.val • T)^N) →
      LinearIndependent K s := by
  sorry

end OMA.S_arxiv_2005_05473
