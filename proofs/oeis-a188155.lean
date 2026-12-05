import OMAStatements.S_oeis_a188155
import Mathlib

/-!
Proof. Every walk shape has both spans at most 9 (kernel computation), so for m >= 9 each
`placed m w` is a quadratic polynomial in m and its third difference vanishes (`T`, by induction
on the list of shapes). This is the recurrence; the lag identity follows from it for n >= 12 and
is a computation for n < 12.
-/

open OMA.S_oeis_a188155

theorem T (L : List Profile) (m : ℕ) (hm : 9 ≤ m) (h : L.all fun w => w.2.1 ≤ 9 ∧ w.2.2 ≤ 9) :
    (L.map (placed (m + 3))).sum = 3 * (L.map (placed (m + 2))).sum -
      3 * (L.map (placed (m + 1))).sum + (L.map (placed m)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, placed, Nat.sub_add_comm (h.1.1.trans hm),
      Nat.sub_add_comm (h.1.2.trans hm)]
    push_cast
    ring

set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188155.main := by
  have R k : sequence (k + 12) = 3 * sequence (k + 11) - 3 * sequence (k + 10) + sequence (k + 9) :=
    T shapes (k + 9) (by omega) (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k
    simp [lag, numerator]
    linarith
