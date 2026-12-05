import Mathlib

open scoped Matrix.Norms.L2Operator

/-!
Source: https://mathoverflow.net/questions/321384

The additive loss from minimizing Frobenius norm in place of spectral norm
is unbounded, already for real 3 by 3 matrices. In the examples, the
identity scaling minimizes Frobenius norm. A nonsingular diagonal
competitor reduces the spectral norm by more than any prescribed amount.
-/

namespace OMA.S_mo_321384

noncomputable def diagonalSimilarity (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => A i j * (d j / d i)

noncomputable def frobeniusSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

theorem main :
    ∀ C : ℝ, 0 ≤ C →
      ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        (∀ i, d i ≠ 0) ∧
          (∀ e : Fin 3 → ℝ, (∀ i, e i ≠ 0) →
            frobeniusSq A ≤ frobeniusSq (diagonalSimilarity A e)) ∧
          C + ‖diagonalSimilarity A d‖ < ‖A‖ := by sorry

end OMA.S_mo_321384
