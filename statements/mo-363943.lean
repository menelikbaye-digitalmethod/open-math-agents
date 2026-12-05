import Mathlib

/-!
Source: https://mathoverflow.net/questions/363943
For a real square matrix with positive off-diagonal entries, the sharp upper bound
on the number of non-metric off-diagonal entries is (n(n-2)) for (n ge 2).
The count is zero in dimensions zero and one.
-/

namespace OMA.S_mo_363943

def PositiveOffDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < A i j

def Nonmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ A i k + A k j < A i j

noncomputable def nonmetricCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact ∑ i : Fin n, (Finset.univ.filter (Nonmetric A i)).card

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), PositiveOffDiagonal A →
      nonmetricCount A ≤ n * (n - 2)) ∧
    (∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, PositiveOffDiagonal A ∧
      nonmetricCount A = n * (n - 2)) := by sorry

end OMA.S_mo_363943
