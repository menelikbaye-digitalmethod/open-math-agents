import Mathlib

/-!
# Minimal recurrence order for bounded derangements of bandwidth 9

Václav Kotěšovec proposed this order on July 7, 2015.
https://oeis.org/A259782
-/
namespace OMA.S_oeis_a259782

noncomputable def sequence (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ∀ i : Fin n, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 9).card

/-- A monic, homogeneous, constant-coefficient recurrence valid from index N. -/
def HasRecurrence (order N : ℕ) : Prop :=
  ∃ c : Fin order → ℚ, ∀ n : ℕ, N ≤ n →
    (sequence (n + order) : ℚ) = ∑ j : Fin order, c j * sequence (n + j.val)

theorem main : HasRecurrence 24566 0 ∧
    ∀ order N : ℕ, HasRecurrence order N → 24566 ≤ order := by
  sorry

end OMA.S_oeis_a259782
