import Mathlib

/-!
# Subspace proximity

Source: https://mathoverflow.net/questions/351591
Credit: @anthoctz

For rank-k projection matrices Π₁, Π₂ of size n × n, the question asks for the best
constant c (depending on n and k) with
  ‖Π₁ - Π₂‖_F² ≤ c ‖Π₁ (Π₁ - Π₂) Π₁‖_F².

Answer: no finite constant exists as soon as 1 ≤ k < n, even if Π₁ and Π₂ are
required to be orthogonal projections (symmetric idempotents): for every real c there
are such projections violating the inequality. (When k = 0 or k = n the two
projections coincide and every c works.) The squared Frobenius norm of M is the sum
of the squares of its entries.
-/

open Matrix

namespace OMA.S_mo_351591

/-- The squared Frobenius norm of a real square matrix. -/
def frobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n → ∀ c : ℝ,
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ,
      P * P = P ∧ Q * Q = Q ∧ Pᵀ = P ∧ Qᵀ = Q ∧ P.rank = k ∧ Q.rank = k ∧
      c * frobSq (P * (P - Q) * P) < frobSq (P - Q) := by
  sorry

end OMA.S_mo_351591
