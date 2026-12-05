import OMAStatements.S_oeis_a091680

/-!
The base-four reverse-and-add trajectory from 9183438626 contains thirteen
palindromes within 60 steps. The initial value counts as step zero, as in
the OEIS convention used by the statement.

Source: https://oeis.org/A091680
Credit: @RiverMint78
-/

namespace A091680Witness

open OMA.S_oeis_a091680

def times : Finset ℕ := {0, 3, 15, 25, 26, 28, 30, 31, 33, 36, 46, 51, 60}

theorem palindrome_at (t : ℕ) (ht : t ∈ times) : IsPalin4 (revAdd4^[t] 9183438626) := by
  simp only [times, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold IsPalin4
  all_goals decide +kernel

end A091680Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091680.main) := by
  intro h
  exact (by decide : ¬ A091680Witness.times.card ≤ 12)
    (h 9183438626 (by decide) A091680Witness.times A091680Witness.palindrome_at)
