import Mathlib

/-!
# Algebraic degree bounds eigenvalue multiplicity

Source: https://arxiv.org/abs/2006.06633

Zilin Jiang, Jonathan Tidor, Yuan Yao, Shengtong Zhang, and Yufei Zhao,
*Spherical Two-Distance Sets and Eigenvalues of Signed Graphs*,
Proposition 7.1 (v2). We state the multiplicity bound for all rational
matrices. Applying it to the adjacency matrix of a signed graph gives
the paper's bound and hence its lower bound on the spectral ratio.
-/

namespace OMA.S_arxiv_2006_06633

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (lam : ℂ),
    IsIntegral ℚ lam →
    ((A.charpoly.map (algebraMap ℚ ℂ)).rootMultiplicity lam) *
      (minpoly ℚ lam).natDegree ≤ n := by sorry

end OMA.S_arxiv_2006_06633
