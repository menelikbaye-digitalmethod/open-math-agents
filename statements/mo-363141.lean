import Mathlib

/-!
# Winter's correlation determinant for point clouds (MathOverflow 363141)

Source: https://mathoverflow.net/questions/363141
-- Credit: @max-otc

Claim (M. Winter's answer): let `p_1, ..., p_n` and `q_1, ..., q_n` be points of `ℝ^d`, each
centered (`∑ p_i = 0`, `∑ q_i = 0`) and full-dimensional (spanning `ℝ^d`). Put
`C_p = ∑ p_i p_iᵀ`, `C_q = ∑ q_i q_iᵀ`, `p'_i = C_p^{-1/2} p_i`, `q'_i = C_q^{-1/2} q_i`,
`C_pq = ∑ p'_i q'_iᵀ` and `δ = det C_pq`. If `δ = ±1`, then there is an orthogonal matrix `X`
with `det X = δ` and `p_i = X q_i` for all `i`.

Conventions: points are vectors `Fin d → ℝ`. `C_p^{-1/2}` is the unique positive definite `S`
with `S * S * C_p = 1`; it is given as a hypothesis `S.PosDef ∧ S * S * C_p = 1`.
The outer product `x xᵀ` is `Matrix.vecMulVec x x`.
-/

namespace OMA.S_mo_363141

theorem main : ∀ (d n : ℕ) (p q : Fin n → Fin d → ℝ)
    (Sp Sq : Matrix (Fin d) (Fin d) ℝ),
    (∑ i, p i = 0) → (∑ i, q i = 0) →
    Submodule.span ℝ (Set.range p) = ⊤ →
    Submodule.span ℝ (Set.range q) = ⊤ →
    Sp.PosDef → Sq.PosDef →
    Sp * Sp * (∑ i, Matrix.vecMulVec (p i) (p i)) = 1 →
    Sq * Sq * (∑ i, Matrix.vecMulVec (q i) (q i)) = 1 →
    (((∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det = 1) ∨
     ((∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det = -1)) →
    ∃ X : Matrix (Fin d) (Fin d) ℝ,
      X.transpose * X = 1 ∧
      X.det = (∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det ∧
      ∀ i, p i = X.mulVec (q i) := by
  sorry

end OMA.S_mo_363141
