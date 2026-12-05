import OMAStatements.S_oeis_a377110

-- p = 2: hits at 0 and 2 with k 0 = 0 force a gap below 4, contradicting the displayed period (4).
open OMA.S_oeis_a377110 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377110.main) := fun h => by
  obtain ⟨k, hk, H, -, hw⟩ := h 2 (by decide)
  obtain ⟨⟨_, p⟩, -⟩ := hw [4] (.head _)
  obtain ⟨j, hj⟩ := (H 0).1 ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := (H 2).1 ⟨2, rfl⟩
  have := p 0
  have := hk.monotone j.zero_le
  have := hk.monotone (hk.lt_iff_lt.1 (by omega : k 0 < k i))
  simp [gap, Nat.mod_one] at *
  omega
