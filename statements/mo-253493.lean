import Mathlib

/-!
# Uniform bounds on ratios of neighboring entries of a matrix exponential

Source: https://mathoverflow.net/questions/253493
Credit: @harryxo

For a ≥ 0 and b > 0, let A_N be the symmetric tridiagonal matrix with diagonal
−aN, −a(N−1), …, aN and off-diagonal entries b. The question asks whether,
for each fixed t in [0, 1], both ratios of consecutive components of
exp(t A_N) applied to the all-ones vector are bounded independently of N.

Formalization notes

* The source indices −N through N correspond to the indices i of
  `Fin (2 * N + 1)` by subtracting N. Two indices are adjacent when their
  natural-number values differ by one.
* The vector is defined by the matrix exponential formula in the source.
* The bounds may depend on a, b and t. The inequalities quantify over every
  N and every neighboring pair in increasing order.
* A disproof would show that some fixed a, b and t admit no such bounds.
-/

namespace OMA.S_mo_253493

def Adjacent {N : ℕ} (i j : Fin (2 * N + 1)) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

instance {N : ℕ} (i j : Fin (2 * N + 1)) : Decidable (Adjacent i j) :=
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

def diagonalRate (N : ℕ) (a : ℝ) (i : Fin (2 * N + 1)) : ℝ :=
  a * ((i.val : ℝ) - N)

def tridiagonal (N : ℕ) (a b : ℝ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal (diagonalRate N a) + Matrix.of (fun i j => if Adjacent i j then b else 0)

noncomputable def solutionVector (N : ℕ) (a b t : ℝ) : Fin (2 * N + 1) → ℝ :=
  (NormedSpace.exp (t • tridiagonal N a b)).mulVec (fun _ => 1)

theorem main : ∀ a b t : ℝ, 0 ≤ a → 0 < b → t ∈ Set.Icc (0 : ℝ) 1 →
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N : ℕ) (i j : Fin (2 * N + 1)), i.val + 1 = j.val →
        solutionVector N a b t j / solutionVector N a b t i ≤ C₁ ∧
        solutionVector N a b t i / solutionVector N a b t j ≤ C₂ := by
  sorry

end OMA.S_mo_253493
