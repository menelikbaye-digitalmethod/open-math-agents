import OMAStatements.S_oeis_a113610

open OMA.S_oeis_a113610 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113610.main) := by
  intro h
  have q {n p} (e : p.Prime) (c : Nat.count Nat.Prime p = n-1) : prime n = p := by
    rw [prime, ←c, Nat.nth_count e]
  have b : prime 16 = 53 := q (by decide) (by decide)
  have c : prime 17 = 59 := q (by decide) (by decide)
  have d : prime 18 = 61 := q (by decide) (by decide)
  have e : prime 19 = 67 := q (by decide) (by decide)
  have t := h 16 (by decide)
  simp only [a,b,c,d,e] at t
  revert t
  decide +kernel
