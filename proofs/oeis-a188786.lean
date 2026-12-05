import OMAStatements.S_oeis_a188786
import Mathlib

open OMA.S_oeis_a188786 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188786.main := by
  have R : ∀ k, sequence (k+7) = 5*sequence (k+6) - 10*sequence (k+5) + 10*sequence (k+4) - 5*sequence (k+3) + sequence (k+2) := fun k => by
    have h := List.all_eq_true.1 (by decide +kernel : shapes.all (fun w => decide (w.2.1 ≤ 2 ∧ w.2.2.1 ≤ 2 ∧ w.2.2.2.1 ≤ 2 ∧ w.2.2.2.2 ≤ 2)) = true)
    unfold S_oeis_a188786.sequence; generalize shapes = L at h
    induction L with
    | nil => simp
    | cons w L ih =>
      obtain ⟨c, a, b, e, f⟩ := w
      obtain ⟨h0, h⟩ := List.forall_mem_cons.1 h
      obtain ⟨h1, h2, h3, h4⟩ : a ≤ 2 ∧ b ≤ 2 ∧ e ≤ 2 ∧ f ≤ 2 := of_decide_eq_true h0
      simp only [List.map_cons, List.sum_cons, ih h]
      simp (disch := omega) only [placed, Nat.cast_sub]
      push_cast; ring
  refine ⟨fun n => ?_, R⟩
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) [lag, numerator, R]
    ring
