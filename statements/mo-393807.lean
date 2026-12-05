import Mathlib

/-!
# Linear combinations of special matrices

Source: https://mathoverflow.net/questions/393807
-- Credit: @max-otc

Given `n`, an *input matrix* is an `n × n` matrix in which every row has at most one nonzero
entry, and that entry is `-1` or `+1`. The `i`-th *output matrix* has every entry of row `i`
equal to `1` and all other entries `0`. The goal is to choose as few input matrices as possible
so that all `n` output matrices are linear combinations of them.

Claim (the asker's belief): `O(n log n)` input matrices suffice. That is, there is a constant
`C` such that for every `n ≥ 2` there is a family of at most `C * n * log n` input matrices whose
real linear span contains all `n` output matrices.

Conventions: linear combinations are taken over `ℝ`; `n ≥ 2` is required so that `log n > 0`.
-/

namespace OMA.S_mo_393807

/-- An input matrix: every entry is in `{-1, 0, 1}` and each row has at most one nonzero entry. -/
def IsInput {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')

/-- The `i`-th output matrix: row `i` is all ones, all other entries are zero. -/
def outputMat {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r _ => if r = i then 1 else 0

theorem main :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, (k : ℝ) ≤ C * n * Real.log n ∧
        ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
          (∀ t, IsInput (M t)) ∧
          ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M) := by
  sorry

end OMA.S_mo_393807
