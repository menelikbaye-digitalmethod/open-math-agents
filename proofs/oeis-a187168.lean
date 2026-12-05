import OMAStatements.S_oeis_a187168
import Mathlib

/-!
Proof. Every walk shape has all three spans at most 6 (kernel computation), so for m >= 6 each
`placed m w` is a cubic polynomial in m and its fourth difference vanishes (`T`, by induction
on the list of shapes). This is the recurrence; the lag identity follows from it for n >= 10 and
is a computation for n < 10.
-/

open OMA.S_oeis_a187168

theorem T (L : List Profile) (m : ℕ) (hm : 6 ≤ m)
    (h : L.all fun w => w.2.1 ≤ 6 ∧ w.2.2.1 ≤ 6 ∧ w.2.2.2 ≤ 6) :
    (L.map (placed (m + 4))).sum = 4 * (L.map (placed (m + 3))).sum -
      6 * (L.map (placed (m + 2))).sum + 4 * (L.map (placed (m + 1))).sum -
      (L.map (placed m)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, placed, Nat.sub_add_comm (h.1.1.trans hm),
      Nat.sub_add_comm (h.1.2.1.trans hm), Nat.sub_add_comm (h.1.2.2.trans hm)]
    push_cast
    ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187168.main := by
  have R k : sequence (k + 10) = 4 * sequence (k + 9) - 6 * sequence (k + 8) +
      4 * sequence (k + 7) - sequence (k + 6) :=
    T shapes (k + 6) (by omega) (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k
    simp [lag, numerator]
    linarith
