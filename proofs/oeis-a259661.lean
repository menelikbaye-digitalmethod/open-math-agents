import OMAStatements.S_oeis_a259661

namespace OMA.S_oeis_a259661
open PowerSeries

lemma cell54 : ∀ t (i : ℤ), cell 54 t i = true ↔ -(t : ℤ) ≤ i ∧ i ≤ t ∧
    (t % 2 = 0 ∧ (i - t) % 4 = 0 ∨ t % 2 = 1 ∧ (i - t) % 4 ≠ 1)
  | 0, i => by simp [cell]; omega
  | t + 1, i => by
    simp [cell, (by decide : ∀ l c r, ruleOut 54 l c r = true ↔ ¬(c = true ↔ l = true ∨ r = true)), cell54 t]
    omega

lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + if (n + 1) % 4 < 2 then 1 else 0 := by
  have := cell54 (n + 1) 0
  rw [a, Finset.sum_range_succ, a, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t h => ?_
    rw [Finset.mem_range] at h
    rw [Nat.succ_sub (by omega), pow_succ]
    split_ifs <;> ring
  · split_ifs <;> simp_all <;> omega

lemma rec4 (m : ℕ) : a (m + 4) = 11 * a (m + 3) - 11 * a (m + 2) + 11 * a (m + 1) - 10 * a m := by
  have := a_succ m; have := a_succ (m + 1); have := a_succ (m + 2); have := a_succ (m + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  split_ifs at * <;> omega

end OMA.S_oeis_a259661

open OMA.S_oeis_a259661 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a259661.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using rec4 m
  rw [show ((1 : PowerSeries ℚ) - X) * (1 - 10 * X) * (1 + X ^ 2) =
    1 - 11 * X + 11 * X ^ 2 - 11 * X ^ 3 + 10 * X ^ 4 by ring]
  ext (_ | _ | _ | _ | m) <;> simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, coeff_mul_X_pow',
    mul_comm _ (C _), coeff_one, show a 0 = 1 by decide, show a 1 = 11 by decide,
    show a 2 = 110 by decide, show a 3 = 1100 by decide] <;>
    (try rw [show _ + 1 + 1 + 1 + 1 = _ + 4 from rfl, rec4]) <;> push_cast <;> ring
