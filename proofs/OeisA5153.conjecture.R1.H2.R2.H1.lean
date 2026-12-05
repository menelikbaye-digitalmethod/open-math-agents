import OMAReductions.R_OeisA5153_conjecture_R1_H2_R2
import Mathlib

/-! `20` is practical (explicit subset sums of its divisors). Every other odd `n ≤ 4310` contradicts the
hypothesis through an explicit `k`. -/

theorem OMA.R_OeisA5153_conjecture_R1_H2_R2.a20 : OeisA5153.A 20 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hd : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{4}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{5}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 5}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2, 5}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2, 5}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{4, 5}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{4, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{5, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 5, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{2, 5, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{1, 2, 5, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{4, 5, 10}, by rw [hd, Finset.coe_subset]; decide, by simp⟩
  · exact ⟨{20}, by rw [hd, Finset.coe_subset]; decide, by simp⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA5153_conjecture_R1_H2_R2.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · exact absurd (h2 0).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 9).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact ⟨1699, 20, by norm_num, OMA.R_OeisA5153_conjecture_R1_H2_R2.a20, by norm_num⟩
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 9).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 11).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 9).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 10).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 9).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 8).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 9).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 7).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 4).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 6).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 5).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 0).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 3).1 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 2).2 (by norm_num)
  · exfalso; revert h1; decide
  · exact absurd (h2 1).2 (by norm_num)
  · exfalso; revert h1; decide
