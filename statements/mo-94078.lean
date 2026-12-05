import Mathlib

/-!
# Generalizing the spectral radius of a unistochastic matrix

Source: https://mathoverflow.net/questions/94078

For a square matrix `A ∈ M_n(ℂ)`, let `B = sqMag A` be the matrix with entries
`B i j = ‖A i j‖ ^ 2`. When `A` is unitary, `B` is unistochastic (doubly stochastic) and has
spectral radius `1` and all column and row `1`-norms equal to `1`. The question asks what can be
said in general for arbitrary `A` about:
1. the column `1`-norms of `B`,
2. the spectral radius (eigenvalues) of `B`, and
3. the column `1`-norms of products of such `B`-type matrices.

What is formalized:
* `colOneNorm` and `rowOneNorm` for `n × n` complex matrices, and `opNorm A` as the
  `ℓ² → ℓ²` operator norm of `Matrix.toEuclideanLin A`.
* Exact unistochastic baseline: if `A * Aᴴ = 1`, every column and row `1`-norm of `sqMag A` is `1`.
* General column/row `1`-norm bounds: every column and row `1`-norm of `sqMag A` is at most
  `(opNorm A) ^ 2`.
* Spectral radius and operator norm bounds: every eigenvalue `μ` of `sqMag A` satisfies
  `‖μ‖ ≤ (opNorm A) ^ 2` (and for `0 < n`, the sharper bounds by the max column `1`-norm and max
  row `1`-norm), and `opNorm (sqMag A) ≤ (opNorm A) ^ 2` via Schur's test; moreover `(opNorm A) ^ 2`
  is attained for every `n ≥ 1` and `c ≥ 0`, while for `n = 2` the spectral radius of `sqMag A` can
  exceed `(ρ(A)) ^ 2` (nilpotent `A₁` with `2` an eigenvalue of `sqMag A₁`) or be strictly smaller
  (`A₂` with eigenvalue `2` and all eigenvalues of `sqMag A₂` bounded by `2 < 4`).
* Product column `1`-norms: for any finite product `P` of matrices `sqMag (A r)`, every column
  `1`-norm of `P` is at most `∏ r, (opNorm (A r)) ^ 2` (and for `0 < n`, at most the product of
  their max column `1`-norms).
-/

namespace OMA.S_mo_94078

/-- Matrix whose `(i, j)` entry is `‖A i j‖ ^ 2` (embedded in `ℂ`). -/
noncomputable def sqMag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((‖A i j‖ ^ 2 : ℝ) : ℂ)

/-- Column `1`-norm of `M` at column `j`: `∑ i, ‖M i j‖`. -/
noncomputable def colOneNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, ‖M i j‖

/-- Row `1`-norm of `M` at row `i`: `∑ j, ‖M i j‖`. -/
noncomputable def rowOneNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, ‖M i j‖

/-- Operator `ℓ² → ℓ²` norm of `A`. -/
noncomputable def opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- Spectral radius, operator norm, and column `1`-norm bounds for `sqMag A` and products
`∏ r, sqMag (A r)`. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      (∀ j : Fin n, colOneNorm (sqMag A) j ≤ opNorm A ^ 2) ∧
      (∀ i : Fin n, rowOneNorm (sqMag A) i ≤ opNorm A ^ 2) ∧
      (A * Matrix.conjTranspose A = 1 →
        (∀ j : Fin n, colOneNorm (sqMag A) j = 1) ∧
        (∀ i : Fin n, rowOneNorm (sqMag A) i = 1)) ∧
      opNorm (sqMag A) ≤ opNorm A ^ 2 ∧
      (∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ (sqMag A).mulVec v = μ • v) →
        ‖μ‖ ≤ opNorm A ^ 2 ∧
        (∀ hn : 0 < n,
          letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) ∧
          ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (rowOneNorm (sqMag A))))) ∧
    (∀ (n : ℕ), 0 < n → ∀ c : ℝ, 0 ≤ c →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, opNorm A = c ∧
        ∃ v : Fin n → ℂ, v ≠ 0 ∧ (sqMag A).mulVec v = ((c ^ 2 : ℝ) : ℂ) • v) ∧
    (∃ A₁ : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A₁.mulVec v = μ • v) → μ = 0) ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (sqMag A₁).mulVec v = (2 : ℂ) • v)) ∧
    (∃ A₂ : Matrix (Fin 2) (Fin 2) ℂ,
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A₂.mulVec v = (2 : ℂ) • v) ∧
      (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (sqMag A₂).mulVec v = μ • v) → ‖μ‖ ≤ 2)) ∧
    (∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (j : Fin n),
      let P := (List.ofFn fun r : Fin k => sqMag (A r)).prod
      colOneNorm P j ≤ ∏ r : Fin k, opNorm (A r) ^ 2 ∧
      (∀ hn : 0 < n,
        letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        colOneNorm P j ≤ ∏ r : Fin k,
          Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag (A r))))) := by
  sorry

end OMA.S_mo_94078
