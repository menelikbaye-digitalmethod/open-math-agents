import Mathlib

open Matrix Finset

namespace OMA.S_mo_134972

/-- Add a ground vertex. The weight from i to ground is the row sum of A. -/
def weights {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    Matrix (Option V) (Option V) ℝ
  | none, none => 0
  | none, some j => ∑ k, A j k
  | some i, none => ∑ k, A i k
  | some i, some j => if i = j then 0 else -A i j

/-- Laplacian of a graph with real, possibly signed, edge weights. -/
def laplacian {V : Type} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then ∑ k, W i k else -W i j

/-- The matrix is the grounded Laplacian of a symmetric signed weighted graph.
Its inverse entries are ratios of signed cycle-cover sums with the
numerator's edge from i to j fixed and omitted from the product. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ),
      A.IsSymm → (∀ i j, A i j ∈ ({-1, 0, 1} : Set ℝ)) → (∀ i, A i i = 1) →
        (weights A).IsSymm ∧
        (laplacian (weights A)).submatrix Option.some Option.some = A ∧
        (A.det ≠ 0 → ∀ i j,
          A⁻¹ i j = A.det⁻¹ * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => σ i = j),
            Equiv.Perm.sign σ • ∏ k ∈ univ.erase i, A (σ k) k) := by
  sorry

end OMA.S_mo_134972
