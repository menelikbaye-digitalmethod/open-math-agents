import OMAStatements.S_oeis_a377118

open OMA.S_oeis_a377118 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377118.main) := by
  intro h
  let d := (2 ∣ a ·)
  have e : Nat.nth d 1 = 2 := Nat.nth_count (p := d) (n := 2) (by decide)
  obtain ⟨k, hk⟩ := ((h 2 Nat.prime_two).2 [1] (by decide)).1
  simpa [gap, e, Nat.mod_one, Nat.nth_zero_of_zero (p := d) (by decide), d] using hk 0
