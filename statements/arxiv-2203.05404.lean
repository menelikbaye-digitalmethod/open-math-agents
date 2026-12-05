import Mathlib

/-!
# The matrix discrete-KdV map is an involution of the cone of positive definite matrices

Source: https://arxiv.org/abs/2203.05404 (Gérard Letac and Jacek Wesołowski, About an extension
of the Matsumoto–Yor property, Section 5 (GMY property for GIG matrices), the Proposition stated
right after the definition of the matrix map F_dK)

> For every distinct α, β > 0 the map F_dK^{(α,β)} is a differentiable involution on
> Ω_+ × Ω_+. Moreover, its Jacobian equals 1.

where, for positive definite matrices x, y of order r,

> F_dK^{(α,β)}(x,y) = ( y(I+αxy)^{−1}(I+βxy), x(I+βyx)^{−1}(I+αyx) ).

What is stated: the involution part of the Proposition, for every order r: for distinct
α, β > 0 and positive definite x, y, both components of F_dK^{(α,β)}(x,y) are positive definite
(so F_dK^{(α,β)} maps Ω_+ × Ω_+ into itself) and F_dK^{(α,β)}(F_dK^{(α,β)}(x,y)) = (x,y).
The differentiability and the value of the Jacobian are not stated here. The case r = 1 is the
scalar map (x,y) ↦ (y(βxy+1)/(αxy+1), x(αxy+1)/(βxy+1)) of Croydon and Sasada.

Conventions: Ω_+ is the cone of real symmetric positive definite r × r matrices, rendered as
`Matrix.PosDef` on `Matrix (Fin r) (Fin r) ℝ` (which includes symmetry); I is `1`; the inverse
is Mathlib's matrix inverse `⁻¹` (all matrices inverted here are invertible, as part of the
proof); scalar multiples are `•`.
-/

namespace OMA.S_arxiv_2203_05404

/-- The map F_dK^{(α,β)}(x,y) = (y(I+αxy)⁻¹(I+βxy), x(I+βyx)⁻¹(I+αyx)). -/
noncomputable def F (r : ℕ) (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)), x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))

theorem main :
    ∀ (r : ℕ) (α β : ℝ), 0 < α → 0 < β → α ≠ β →
      ∀ x y : Matrix (Fin r) (Fin r) ℝ, x.PosDef → y.PosDef →
        (F r α β x y).1.PosDef ∧ (F r α β x y).2.PosDef ∧
          F r α β (F r α β x y).1 (F r α β x y).2 = (x, y) := by
  sorry

end OMA.S_arxiv_2203_05404
