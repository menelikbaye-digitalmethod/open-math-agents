import OMAReductions.R_oeis_a279040_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a279040_R1.H1 := by
  change OMA.S_oeis_a279040.T 503222
  refine ⟨251611, 523, by decide, ⟨?_, ?_⟩, by decide⟩
  · change Nat.Prime 523 ∧ Nat.Prime 502699
    norm_num
  · intro p hp
    change Nat.Prime p ∧ Nat.Prime (503222 - p) at hp
    change 523 ≤ p
    by_contra! h
    interval_cases p <;> norm_num at hp
