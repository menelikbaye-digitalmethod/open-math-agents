import OMAStatements.S_oeis_a338776

-- Idea: for x in GB(2n) the complement |x - 2n| is prime, since otherwise its least prime factor
-- is at most sqrt(2n) and divides x * (x - 2n). Part 2 follows from part 1, with 4 = 2 + 2.
open OMA.S_oeis_a338776 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338776.main := by
  refine (fun h => ⟨h, fun H m hm ⟨k, hk⟩ => if h3 : 3 ≤ k then hk ▸ two_mul k ▸ h k h3 (H k h3)
    else ⟨2, 2, by decide, by decide, by omega⟩⟩) fun n hn ha => ?_
  simp [a, GB, Finset.Nonempty] at ha
  obtain ⟨x, hI, hp, hq⟩ := ha
  exact ⟨x, (x-2*n:ℤ).natAbs, hp, by_contra fun hr => hq _
    (Nat.le_sqrt'.2 (by have := Nat.minFac_sq_le_self (by omega) hr; omega))
    (Nat.minFac_prime (by omega))
    ((Int.natCast_dvd.2 (Nat.minFac_dvd _)).mul_left _), by omega⟩
