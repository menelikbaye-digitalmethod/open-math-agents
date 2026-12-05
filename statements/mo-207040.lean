import Mathlib
/-! # Geometric/algebraic interpretation of quadratic points of rank r
https://mathoverflow.net/questions/207040

In the analytic coordinates in the question, let `Q` be the quadratic term of the local equation. Its polar map has rank `r`. The translation directions along which the tangent quadratic polynomial is constant form an `(n-r)`-dimensional space (the affine vertex); the matrix of the polar map in the coordinate basis and its dual is symmetric of rank `r`.
-/
namespace OMA.S_mo_207040
theorem main : ∀ (n r : ℕ) (Q : QuadraticForm ℂ (Fin n → ℂ)),
  let B := QuadraticMap.associated Q
  let e := Pi.basisFun ℂ (Fin n)
  let A := LinearMap.toMatrix e e.dualBasis B
  Module.finrank ℂ (LinearMap.range B) = r →
    A.IsSymm ∧ A.rank = r ∧
    (∀ v, v ∈ LinearMap.ker B ↔ ∀ x, Q (x + v) = Q x) ∧
    r + Module.finrank ℂ (LinearMap.ker B) = n := by sorry
end OMA.S_mo_207040
