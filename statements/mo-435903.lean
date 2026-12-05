import Mathlib

/-!
# any ideas on how to solve matrix equation like this $X A_i Y = B_i$

Source: https://mathoverflow.net/questions/435903
Credit: @marcusbuffett
-/

namespace OMA.S_mo_435903

open scoped BigOperators

/-- The matrix least-squares objective in the question need not have an
argmin, even with real entries and diagonal coefficient matrices. -/
def loss {m r s n : ℕ}
    (A : Fin n → Matrix (Fin r) (Fin r) ℝ)
    (B : Fin n → Matrix (Fin m) (Fin s) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin s) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ((X * A i * Y - B i) j k) ^ 2

theorem main :
    ∃ (m r s n : ℕ) (A : Fin n → Matrix (Fin r) (Fin r) ℝ)
      (B : Fin n → Matrix (Fin m) (Fin s) ℝ),
      (∀ i j k, j ≠ k → A i j k = 0) ∧
      ¬ ∃ X Y, ∀ X' Y', loss A B X Y ≤ loss A B X' Y' := by
  sorry

end OMA.S_mo_435903
