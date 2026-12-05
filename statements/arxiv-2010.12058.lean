import Mathlib

/-!
# The block Pythagorean identity

Erin Carson, Kathryn Lund, Miroslav Rozložník, and Stephen Thomas,
*Block Gram-Schmidt algorithms and their stability properties*, Theorem 1, equations (4) and (5).
https://arxiv.org/abs/2010.12058

If two full-column-rank blocks have orthogonal column spaces, the Gram matrix
of their sum is the sum of their Gram matrices. The same identity holds for the
upper triangular factors of economic QR decompositions of the three blocks.
-/

namespace OMA.S_arxiv_2010_12058

theorem main : ∀ (n s : ℕ) (X Y Z : Matrix (Fin n) (Fin s) ℝ)
    (_hX : LinearIndependent ℝ X.transpose) (_hY : LinearIndependent ℝ Y.transpose)
    (_hZ : LinearIndependent ℝ Z.transpose) (hadd : X = Y + Z)
    (horth : Y.transpose * Z = 0),
    X.transpose * X = Y.transpose * Y + Z.transpose * Z ∧
    ∀ (Q U V : Matrix (Fin n) (Fin s) ℝ) (R S T : Matrix (Fin s) (Fin s) ℝ),
      X = Q * R → Y = U * S → Z = V * T →
      Q.transpose * Q = 1 → U.transpose * U = 1 → V.transpose * V = 1 →
      R.IsUpperTriangular → S.IsUpperTriangular → T.IsUpperTriangular →
      R.transpose * R = S.transpose * S + T.transpose * T := by
  sorry

end OMA.S_arxiv_2010_12058
