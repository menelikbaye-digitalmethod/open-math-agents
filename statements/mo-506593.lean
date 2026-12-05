import Mathlib

/-!
# Concentrating sparsity by grouping adjacent terms

Question posed by Mizar at https://mathoverflow.net/questions/506593.
Lean formalization by @jacklarmer with Codex.
-/

namespace OMA.S_mo_506593

open Finset

noncomputable section

/-- Only the first `n` values of `a` belong to the tuple. -/
def SparseAt (δ : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop := by
  classical
  exact (((range n).filter (fun i => δ * ((∑ j ∈ range n, a j) / n) ≤ a i)).card : ℝ)
    ≤ δ * n

/-- The zero-based block indexed by `i` starts at `h + i*k`. -/
def grouped (a : ℕ → ℝ) (h k i : ℕ) : ℝ :=
  ∑ j ∈ range k, a (h + i*k + j)

/-- Mizar's question, MathOverflow 506593. -/
def Concentration : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (a : ℕ → ℝ), m ≤ n → (∀ i < n, 0 < a i) →
      SparseAt δ n a →
        ∃ (h k : ℕ), 0 < k ∧ h + m*k ≤ n ∧ SparseAt ε m (grouped a h k)

theorem main : Concentration := by sorry

end
end OMA.S_mo_506593
