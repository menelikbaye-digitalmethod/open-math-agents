import Mathlib

/-!
# Binary rank-balanced decompositions and the empty minimum

Source: https://mathoverflow.net/questions/198407
Credit: @marcusbuffett

A support submatrix belongs to the family exactly when its column space and
that of the complementary part are linearly isomorphic (ranks over ℝ).
For the identity there is an explicit description: select exactly half the
diagonal positions. In odd dimension the family is empty at a matrix of
full rank, so the proposed inner minimum need not exist.
-/

namespace OMA.S_mo_198407

open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def binary {n : ℕ} (M : Mat n) := ∀ i j, M i j = 0 ∨ M i j = 1

def balanced {n : ℕ} (M Q : Mat n) :=
  binary Q ∧ binary (M - Q) ∧ Q.rank = (M - Q).rank

def selectDiag {n : ℕ} (s : Finset (Fin n)) : Mat n :=
  diagonal fun i => if i ∈ s then (1 : ℝ) else 0

theorem main :
    (∀ (n : ℕ) (M Q : Mat n), binary M → (balanced M Q ↔
      binary Q ∧ (∀ i j, Q i j ≤ M i j) ∧
      Nonempty (LinearMap.range Q.mulVecLin ≃ₗ[ℝ] LinearMap.range (M-Q).mulVecLin))) ∧
    (∀ (n : ℕ) (Q : Mat n), balanced 1 Q ↔
      ∃ s : Finset (Fin n), Q = selectDiag s ∧ 2 * s.card = n) ∧
    (∀ n : ℕ, Odd n → ¬ ∃ Q : Mat n, balanced 1 Q) := by sorry

end OMA.S_mo_198407
