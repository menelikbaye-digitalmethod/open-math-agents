import Mathlib

/-!
# Perturbation of invariant subspaces

Source: https://mathoverflow.net/questions/188432
Question by Vanya (MathOverflow, 2014).

Let `A, B ∈ GL(n, ℝ)` be sufficiently close in the usual (Frobenius/Euclidean) metric on
matrices, and suppose `A` stabilizes a `k`-dimensional subspace `U ⊆ ℝ^n` and `B` stabilizes
a `k`-dimensional subspace `V ⊆ ℝ^n`, where `0 < k < n` (reading `0 < k < dim V` in the source
as the obvious typo for `0 < k < n`). The question asks whether there exists a metric on the
set of `k`-dimensional subspaces of `ℝ^n` in which `U` and `V` must be close whenever `A` and
`B` are sufficiently close.

Formalized here as the positive assertion (which `OMA.disproof` refutes, showing that even
with `A_η = !![1, η; 0, 1]` and `B_η = !![1, 0; η, 1]` having unique 1-dimensional invariant
subspaces `span {![1, 0]}` and `span {![0, 1]}`, no metric can force `U` and `V` to be close).
-/

namespace OMA.S_mo_188432

open scoped Matrix.Norms.Frobenius

/-- The type of `k`-dimensional linear subspaces of `ℝ^n`. -/
def SubspaceK (n k : ℕ) : Type :=
  {U : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ U = k}

/-- A subspace `U` of `ℝ^n` is stabilized by (invariant under) a matrix `A`. -/
def IsInvariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (U : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ v ∈ U, A.mulVec v ∈ U

/-- Positive claim: for every `0 < k < n`, there exists a metric on `SubspaceK n k` making
invariant `k`-dimensional subspaces vary continuously with matrices in `GL(n, ℝ)`. -/
theorem main :
    ∀ (n k : ℕ), 0 < k → k < n →
      ∃ (inst : MetricSpace (SubspaceK n k)),
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (A B : Matrix.GeneralLinearGroup (Fin n) ℝ) (U V : SubspaceK n k),
            dist (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) < δ →
            IsInvariant (A : Matrix (Fin n) (Fin n) ℝ) U.1 →
            IsInvariant (B : Matrix (Fin n) (Fin n) ℝ) V.1 →
            @dist (SubspaceK n k) inst.toDist U V < ε := by
  sorry

end OMA.S_mo_188432
