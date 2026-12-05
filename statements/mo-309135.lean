import Mathlib

/-!
# Maximum dimension of a space of n×n real matrices with at least k nonzero eigenvalues

Source: https://mathoverflow.net/questions/309135
Credit: @yhay81

Let `ρ_k(n)` be the maximum dimension of a subspace `V` of the real `n × n` matrices such that
every nonzero matrix in `V` has at least `k` nonzero eigenvalues (eigenvalues of a real matrix
are taken in `ℂ`). The question recalls Adams' value of `ρ_n(n)`, says that it is easy to see
that `ρ_1(n) = (n+1 choose 2)` (the bound is attained by the symmetric matrices, and a larger
subspace meets the strictly upper triangular matrices, which are nilpotent), and asks what is
known about `ρ_k(n)` for `1 < k < n`.

Stated here is the claim `ρ_1(n) = (n+1 choose 2)` for every `n`: `(n+1 choose 2)` is the
greatest dimension of a subspace all of whose nonzero elements have a nonzero complex
eigenvalue. Adams' theorem and the open question about `1 < k < n` are not stated.
-/

namespace OMA.S_mo_309135

/-- `A` has a nonzero eigenvalue, as a complex matrix. -/
def HasNonzeroEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ

theorem main :
    ∀ n : ℕ, IsGreatest {d : ℕ | ∃ V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        (∀ A ∈ V, A ≠ 0 → HasNonzeroEigenvalue A) ∧ Module.finrank ℝ V = d}
      ((n + 1).choose 2) := by
  sorry

end OMA.S_mo_309135
