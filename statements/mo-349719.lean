import Mathlib

/-!
# MathOverflow 349719: random matrix with given singular values

Source: https://mathoverflow.net/questions/349719
-- Credit: @max-otc

Let `σ₁ ≥ ... ≥ σₙ ≥ 0` with `∑ σᵢ² = 1`, `D = diag σ`, and let `U, V` be independent
Haar-distributed on `O(n)`. Put `A = U D Vᵀ` and
`f_σ(A) = ∑_{i ≠ j} A_{ij}²`. Define
`g_σ(t) = P(f_σ(A) ≤ 2t) / P(f_σ(A) ≤ t)` for `0 < t < 1/2`.

Claim (Conjecture 1 of the question, as currently stated, for `n ≥ 5`): for every
`0 < t < 1/2`, `g_σ(t)` is maximized when `σ₁ = ... = σₙ = 1/√n`, i.e.
`g_σ(t) ≤ g_{(1/√n,...,1/√n)}(t)` for all admissible `σ`.

Conventions: `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ` with its Borel σ-algebra; Haar
probability measure is any probability measure `μ` that is a Haar measure (unique on a
compact group); `U, V` independent is the product measure `μ.prod μ`.
-/

namespace OMA.S_mo_349719

open MeasureTheory Matrix

instance (n : ℕ) : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _

instance (n : ℕ) : BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨rfl⟩

/-- The matrix `A = U D Vᵀ` with `D = diag σ`. -/
noncomputable def A {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ

/-- `f_σ(A)`: the sum of squares of the off-diagonal entries of `A`. -/
noncomputable def f {n : ℕ} (σ : Fin n → ℝ)
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (A σ U V i j) ^ 2 else 0

/-- `g_σ(t) = P(f_σ(A) ≤ 2t) / P(f_σ(A) ≤ t)` where `U, V` are independent with law `μ`. -/
noncomputable def g {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((μ.prod μ) {p | f σ p.1 p.2 ≤ 2 * t}).toReal /
    ((μ.prod μ) {p | f σ p.1 p.2 ≤ t}).toReal

theorem main : ∀ n : ℕ, 5 ≤ n →
    ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
      [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
    ∀ t : ℝ, 0 < t → t < 1 / 2 →
    ∀ σ : Fin n → ℝ, Antitone σ → (∀ i, 0 ≤ σ i) → ∑ i, (σ i) ^ 2 = 1 →
      g μ σ t ≤ g μ (fun _ => 1 / Real.sqrt n) t := by
  sorry

end OMA.S_mo_349719
