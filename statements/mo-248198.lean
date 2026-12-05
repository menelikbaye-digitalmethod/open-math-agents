import Mathlib

/-!
# Maximizing trace of V^T A V for A symmetric (alternate proof with min/max-theorem)

Source: https://mathoverflow.net/questions/248198
Credit: @faddat

The question asks for a proof of the following proposition (the Ky Fan maximum principle):

  Let A in R^{n,n} be a real, symmetric matrix with eigenvalues
  lambda_1 >= lambda_2 >= ... >= lambda_n, then
  max { tr(V^t A V) | V in R^{n,k}, V^t V = Id_k } = sum_{i=1}^k lambda_i.

(The question writes the summand as lambda_k, an evident typo for lambda_i; the asker's own
argument and both answers make clear that the sum of the k largest eigenvalues is meant.)

Formalisation choices.
* `A.IsHermitian` for a real matrix says exactly that `A` is symmetric.
* `hA.eigenvalues₀ : Fin (Fintype.card (Fin n)) → ℝ` is Mathlib's list of the eigenvalues of `A`
  with multiplicity in non-increasing order (`Matrix.IsHermitian.eigenvalues₀_antitone`,
  `Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀`), so index `i` (0-based) carries
  lambda_{i+1}; the sum over the indices `i < k` is lambda_1 + ... + lambda_k.
* `V` ranges over real `n × k` matrices with `Vᵀ * V = 1` (orthonormal columns).
* `IsGreatest S m` says that `m` is the maximum of the set `S` (it is attained and is an upper
  bound), which is the meaning of `max` in the question.
* The hypothesis `k ≤ n` is implicit in the question: for `k > n` there is no such `V`.
-/

namespace OMA.S_mo_248198

/-- Ky Fan maximum principle: the maximum of `tr(Vᵀ A V)` over real `n × k` matrices `V` with
orthonormal columns equals the sum of the `k` largest eigenvalues of the symmetric matrix `A`. -/
theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), k ≤ n →
    IsGreatest
      {t : ℝ | ∃ V : Matrix (Fin n) (Fin k) ℝ, V.transpose * V = 1 ∧
        t = (V.transpose * A * V).trace}
      (∑ i : Fin (Fintype.card (Fin n)), if (i : ℕ) < k then hA.eigenvalues₀ i else 0) := by
  sorry

end OMA.S_mo_248198
