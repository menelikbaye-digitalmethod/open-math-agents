import OMAStatements.S_oeis_a075568

open OMA.S_oeis_a075568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075568.main) := by
  intro h
  have h53 : value 16 = 53 := by decide +kernel
  have h61 : value 18 = 61 := by decide +kernel
  have h71 : value 19 = 71 := by decide +kernel
  obtain ⟨_, hle⟩ := h 16 h53 18 (by decide)
  rw [h71] at hle
  have hmem : 67 ∈ {p : ℕ | p.Prime ∧ value 18 < p} := by
    rw [h61]
    decide
  exact (by decide : ¬ (71 ≤ 67)) (hle hmem)
