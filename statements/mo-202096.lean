import Mathlib

/-!
A finite example illustrating why entrywise mean zero and pairwise
independence alone do not force a symmetric matrix to be nonsingular. Choose
three independent uniform signs and conjugate the matrix with diagonal 1
and off-diagonal -1/2 by their diagonal sign matrix. Every resulting 3 × 3
matrix is singular, its off-diagonal entries have mean zero and lie strictly
between -1 and 1, and any two distinct off-diagonal entries are independent.

Source: https://mathoverflow.net/questions/202096
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_202096

def matrix (s : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℚ := fun i j =>
  if i = j then 1 else if s i = s j then -1 / 2 else 1 / 2

theorem main :
    (∀ s : Fin 3 → Bool, (matrix s).det = 0 ∧ ∀ i, matrix s i i = 1) ∧
    (∀ s : Fin 3 → Bool, ∀ i j, i ≠ j → -1 < matrix s i j ∧ matrix s i j < 1) ∧
    (∀ i j : Fin 3, i ≠ j → ∑ s : Fin 3 → Bool, matrix s i j = 0) ∧
    (∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      ¬ (i = k ∧ j = l) → ¬ (i = l ∧ j = k) → ∀ u v : Bool,
      (Finset.univ.filter (fun s : Fin 3 → Bool =>
        decide (s i = s j) = u ∧ decide (s k = s l) = v)).card = 2) := by sorry

end OMA.S_mo_202096