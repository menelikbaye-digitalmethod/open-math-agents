import Mathlib

/-!
# Quadratic matrix equation for a rectangular X with Hermitian parameters

Source: https://mathoverflow.net/questions/292946
Problem by Saheb (MathOverflow; CC BY-SA 3.0).

Let A (n × n) and B (p × p) be complex Hermitian matrices with p < n. The question asks
to find a matrix X (n × p) with X* A X = B. We state the complete solvability criterion:
such an X exists if and only if B has at most as many positive eigenvalues as A and at
most as many negative eigenvalues as A (eigenvalues counted with multiplicity). In the
positive definite case mentioned in the question the criterion always holds.
-/

namespace OMA.S_mo_292946

theorem main : ∀ (n p : ℕ), p < n → ∀ (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin p) (Fin p) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∃ X : Matrix (Fin n) (Fin p) ℂ, X.conjTranspose * A * X = B) ↔
      (Finset.univ.filter fun j => 0 < hB.eigenvalues j).card ≤
          (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ∧
        (Finset.univ.filter fun j => hB.eigenvalues j < 0).card ≤
          (Finset.univ.filter fun i => hA.eigenvalues i < 0).card := by
  sorry

end OMA.S_mo_292946
