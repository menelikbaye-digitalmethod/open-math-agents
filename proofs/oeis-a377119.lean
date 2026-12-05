import OMAStatements.S_oeis_a377119

open OMA.S_oeis_a377119 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377119.main) := fun h => by
  have := h.2.1 0
  have b : Nat.nth (fun n => 2 ∣ a n) 1 = 3 := (by decide : Nat.count (fun n => 2 ∣ a n) 3 = 1) ▸ Nat.nth_count (by decide : 2 ∣ a 3)
  simp [gap, b, Nat.nth_zero_of_zero (p := fun n => 2 ∣ a n) (by decide)] at this
