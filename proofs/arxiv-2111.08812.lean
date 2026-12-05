import OMAStatements.S_arxiv_2111_08812
import Mathlib

open OMA.S_arxiv_2111_08812 in
theorem OMA.pascalInt (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    chooseInt (m - 1) k + chooseInt (m - 1) (k - 1) = chooseInt m k := by
  unfold chooseInt
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases lt_trichotomy k 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · subst h
    simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have h1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have h2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    rw [h1, h2, Nat.choose_succ_succ', add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08812.main := by
  intro n l d
  unfold OMA.S_arxiv_2111_08812.predictedRank
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul]
  congr 1
  have e : ((d : ℤ) - 1) - 2 * (i : ℤ) = ((d : ℤ) - 2 * (i : ℤ)) - 1 := by ring
  rw [e, Nat.sub_zero]
  exact OMA.pascalInt _ Nat.one_le_two_pow _
