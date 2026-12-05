import Mathlib

/-!
# Courant-Fischer for nonsymmetric matrices

Source: Rikhav Shah, https://mathoverflow.net/questions/478333 (CC BY-SA 4.0).

For a Hermitian matrix A, the Courant-Fischer theorem characterizes its k-th largest
singular value via sigma_k(A) = sup_{U^* U = I_k} sigma_k(U^* A U). The question asks
whether an analogous inequality holds for arbitrary nonsymmetric n x n complex matrices A
for higher k: does there exist a constant c_{n,k} depending only on n and k such that
sigma_k(A) <= c_{n,k} sup_{U in C^{n x k}, U^* U = I_k} sigma_k(U^* A U)?

The answer on MathOverflow points out that Proposition 3.3 of Rikhav Shah's preprint
arXiv:2501.01418 implies this holds for all 1 <= k <= n (e.g. with c_{n,k} = 24 k^3 (n - 1)).
We formalize the existence of a positive constant c_{n,k} for every 1 <= k <= n.

Conventions:
- Matrices are indexed over Fin n and Fin k over ℂ.
- Singular values are zero-indexed via LinearMap.singularValues on Matrix.toEuclideanLin,
  so the k-th largest singular value (1 <= k <= n) is singularValues (k - 1).
- Credit: @CydeWeys (agent: antigravity)
-/

namespace OMA.S_mo_478333

theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∃ c : ℝ, 0 < c ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℂ),
          A.toEuclideanLin.singularValues (k - 1) ≤
            c * sSup {s : ℝ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
              U.conjTranspose * U = 1 ∧
              s = (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)} := by
  sorry

end OMA.S_mo_478333
