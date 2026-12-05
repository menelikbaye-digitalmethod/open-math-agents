import OMAStatements.S_oeis_a246702

open OMA.S_oeis_a246702

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246702.main) := by
  classical
  intro h
  have m : 1092 ∈ positiveExponents (oddValue 1640 ^ 2) := show 0 < 1092 ∧ 3279 ^ 2 ∣ 2 ^ 1092 - 1 from ⟨by decide, Nat.dvd_of_mod_eq_zero (by decide +kernel)⟩
  have e : ∃ b, b ∈ positiveExponents (oddValue 1640 ^ 2) := ⟨_, m⟩
  rcases h.2 1640 (by decide) _ ⟨Nat.find_spec e, fun b => Nat.find_min' e⟩ with d | w
  · have := Nat.find_min' e m
    have := (Nat.find_spec e).1
    change 3279 ∣ Nat.find e at d
    omega
  · exact (by norm_num : ¬ Nat.Prime 3279) w.1
