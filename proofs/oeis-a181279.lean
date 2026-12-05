import OMAStatements.S_oeis_a181279
import Mathlib

/-!
Proof. `cv n` tabulates `completions n` on the 82 states (`ce`), so the recurrence at k = 0 is a
kernel computation on tables (`B`). The step `advance` is linear and applies the same `step` to
every summand, so the recurrence at k + 1 follows from the one at k summand by summand (`R`).
The lag identity is `R` for n >= 10 and a table computation below.
-/

open OMA.S_oeis_a181279

def cv : ℕ → List ℤ
  | 0 => (List.finRange 82).map finalCount
  | n + 1 => (List.finRange 82).map (advance fun t => (cv n).getD t 0)

theorem gd (f : State → ℤ) (s : State) : ((List.finRange 82).map f).getD s 0 = f s := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem ce : ∀ n (s : State), completions n s = (cv n).getD s 0
  | 0, s => (gd _ s).symm
  | n + 1, s => by rw [completions, funext (ce n), cv, gd]

set_option maxHeartbeats 400000000 in
theorem B : ∀ i < 82, (cv 10).getD i 0 = 14 * (cv 9).getD i 0 - 36 * (cv 8).getD i 0 -
    216 * (cv 7).getD i 0 + 1056 * (cv 6).getD i 0 - 384 * (cv 5).getD i 0 -
    3584 * (cv 4).getD i 0 + 4096 * (cv 3).getD i 0 := by
  decide +kernel

theorem R : ∀ k (s : State), completions (k + 10) s =
    14 * completions (k + 9) s - 36 * completions (k + 8) s - 216 * completions (k + 7) s +
      1056 * completions (k + 6) s - 384 * completions (k + 5) s - 3584 * completions (k + 4) s +
      4096 * completions (k + 3) s := by
  intro k
  induction k with
  | zero =>
    intro s
    simpa only [ce, zero_add] using B s s.2
  | succ k ih =>
    intro s
    change advance _ s = 14 * advance _ s - 36 * advance _ s - 216 * advance _ s +
      1056 * advance _ s - 384 * advance _ s - 3584 * advance _ s + 4096 * advance _ s
    simp only [advance, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold nextValue
    cases step s c
    · simp
    · exact ih _

set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a181279.main := by
  refine ⟨fun n => ?_, fun k => R k 0⟩
  rcases lt_or_ge n 10 with h | h
  · simp only [lag, OMA.S_oeis_a181279.sequence, ce]
    interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k 0
    simp [lag, numerator, OMA.S_oeis_a181279.sequence]
    linarith
