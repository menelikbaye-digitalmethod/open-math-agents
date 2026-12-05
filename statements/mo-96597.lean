import Mathlib

open scoped BigOperators

namespace OMA.S_mo_96597

/-- One black-box product with the implicit orthogonal matrix `W`:
the query `(false, v)` returns `W v` and the query `(true, v)` returns `Wᵀ v`. -/
def answer {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (q : Bool × (Fin n → ℝ)) : Fin n → ℝ :=
  if q.1 then W.transpose.mulVec q.2 else W.mulVec q.2

/-- The answers received after `t` adaptive queries: the strategy `step` chooses the next
query (a product with `W` or with `Wᵀ`, and the vector) from all answers received so far. -/
def transcript {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ)) : ℕ → List (Fin n → ℝ)
  | 0 => []
  | t + 1 => transcript W step t ++ [answer W (step (transcript W step t))]

/-- The Euclidean norms of the columns of `M = Σ W`, where `Σ = diag σ`. -/
noncomputable def colNorms {n : ℕ} (σ : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i => Real.sqrt (∑ j, (Matrix.diagonal σ * W) j i ^ 2)

/-- The adaptive strategy `step` followed by the post-processing `output` computes all column
norms of `Σ W` exactly from `k` matrix-vector products, for every orthogonal `W`
(the diagonal `Σ = diag σ` is known; `W` is only accessible through products with `W`, `Wᵀ`). -/
def Computes {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (output : List (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ W ∈ Matrix.orthogonalGroup (Fin n) ℝ, output (transcript W step k) = colNorms σ W

/-- MO 96597. Answer: essentially no gain is possible. When the diagonal entries of `Σ` have
distinct absolute values, the column norms of `M = Σ W` can be computed exactly from `n - 1`
products with `Wᵀ` (one fewer than the naive `n`), but no adaptive algorithm using at most
`n - 2` products with `W` or `Wᵀ` computes them for all orthogonal `W`. -/
theorem main :
    ∀ (n : ℕ) (σ : Fin n → ℝ), Function.Injective (fun i => σ i ^ 2) →
      (∃ step output, Computes σ (n - 1) step output) ∧
      ∀ k, k + 2 ≤ n → ∀ step output, ¬ Computes σ k step output := by
  sorry

end OMA.S_mo_96597
