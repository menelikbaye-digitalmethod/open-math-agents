import Mathlib

/-!
# Equal leverage scores for a weighted sum of rank-one matrices

Source: https://mathoverflow.net/questions/389386

The proposed equations need not have a solution. There are vectors for which positive
definite weighted sums exist with weights in the simplex, but no such weighted sum
makes all the displayed traces equal.
-/

namespace OMA.S_mo_389386

def outer {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec x x

def weighted {d k : ℕ} (x : Fin k → Fin d → ℝ) (a : Fin k → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, a i • outer (x i)

theorem main :
    ∃ (d k : ℕ) (x : Fin k → Fin d → ℝ), 0 < d ∧ d ≤ k ∧
      (∃ a : Fin k → ℝ, (∀ i, a i ∈ Set.Icc 0 1) ∧ (∑ i, a i) = 1 ∧
        (weighted x a).PosDef) ∧
      ¬ ∃ a : Fin k → ℝ, (∀ i, a i ∈ Set.Icc 0 1) ∧ (∑ i, a i) = 1 ∧
        (weighted x a).PosDef ∧ ∀ j l, j ≠ l →
          ((weighted x a)⁻¹ * outer (x j)).trace =
            ((weighted x a)⁻¹ * outer (x l)).trace := by
  sorry

end OMA.S_mo_389386
