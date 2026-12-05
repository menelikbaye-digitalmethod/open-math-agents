import Mathlib

/-!
# Optimal allocation of the residual covariance budget

Tao Xu, Wang Xi, and Jianping He,
*Near-Optimal Mixed Strategy for Zero-Sum Linear-Quadratic Differential Games*,
Appendix C, Step 1(ii) in the proof of Theorem 3.
https://arxiv.org/abs/2605.30886

With the mean fixed, the energy left for Player 2 is a nonnegative trace
budget. Zero covariance is optimal when the top eigenvalue of the symmetric
weight is nonpositive. Otherwise, an optimal covariance assigns the full
budget to one unit principal eigenvector. The top eigenvalue is characterized
by its eigenvector and the positive semidefinite upper bound on the weight.
-/

open Matrix

namespace OMA.S_arxiv_2605_30886

theorem main : ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (eig c : ℝ), Q.IsHermitian →
    v ⬝ᵥ v = 1 → Q *ᵥ v = eig • v →
    (eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).PosSemidef →
    0 ≤ c →
    let candidate : Matrix (Fin n) (Fin n) ℝ := if 0 < eig then c • vecMulVec v v else 0
    candidate.PosSemidef ∧ candidate.trace ≤ c ∧
      (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S.trace ≤ c →
        (Q * S).trace ≤ (Q * candidate).trace) ∧
      (0 < eig → candidate.trace = c) := by
  sorry

end OMA.S_arxiv_2605_30886
