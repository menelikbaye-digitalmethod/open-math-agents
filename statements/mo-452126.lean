import Mathlib

/-!
# Dimension of a subspace of n x n real symmetric matrices

Source: https://mathoverflow.net/questions/452126
Credit: @Andyi955

Let `n >= 1` be a natural number, and let `W` be a nontrivial subspace of `n x n` real symmetric
matrices such that for every nonzero vector `x` in `ℝ^n` there exists a nonzero vector `a` in
`ℝ^n` with `x a^T + a x^T ∈ W`. The problem asks to prove that `dim_ℝ W >= n`.

## Encoding

* Vectors in `ℝ^n` are modeled as functions `Fin n → ℝ`, and `n x n` real matrices as
  `Matrix (Fin n) (Fin n) ℝ`.
* Symmetry of a matrix `M` is `M.IsSymm`.
* `symRankTwo x a` is the matrix `x a^T + a x^T`, whose `(i, j)` entry is `x i * a j + a i * x j`.
* A nontrivial subspace of `n x n` real symmetric matrices is a submodule
  `W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` satisfying `W ≠ ⊥` and `∀ M ∈ W, M.IsSymm`.
* The dimension of `W` over `ℝ` is `Module.finrank ℝ W`.
-/

namespace OMA.S_mo_452126

/-- The symmetric matrix `x a^T + a x^T` formed from two vectors `x, a : Fin n → ℝ`. -/
def symRankTwo {n : ℕ} (x a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x i * a j + a i * x j

/-- **MathOverflow #452126**: If `W` is a nontrivial subspace of `n × n` real symmetric matrices
(`n ≥ 1`) such that for every nonzero `x : Fin n → ℝ` there exists a nonzero `a : Fin n → ℝ`
with `x a^T + a x^T ∈ W`, then `dim_ℝ W ≥ n`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)),
        W ≠ ⊥ →
        (∀ M ∈ W, M.IsSymm) →
        (∀ x : Fin n → ℝ, x ≠ 0 → ∃ a : Fin n → ℝ, a ≠ 0 ∧ symRankTwo x a ∈ W) →
        n ≤ Module.finrank ℝ W := by
  sorry

end OMA.S_mo_452126
