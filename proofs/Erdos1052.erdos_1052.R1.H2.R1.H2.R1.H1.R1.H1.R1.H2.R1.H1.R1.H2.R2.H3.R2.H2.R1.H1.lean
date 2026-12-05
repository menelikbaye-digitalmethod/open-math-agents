import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1

private def modulus : ℕ := 2^16*3*5*7*19*31*223*607*3967*8191*19423

-- A divisor below 30 proves that either z or 2*z-1 is composite.
private def hasObstruction (z : ℕ) : Bool :=
  decide (modulus % (z+1) ≠ 0 ∨ ∃ d < 30, 2 ≤ d ∧ (d ∣ z ∨ d ∣ 2*z-1))

set_option maxRecDepth 8192 in
private theorem window : (List.range 75).all (fun b =>
    (List.range' (41251 + 300*b) 100 3).all (fun z => decide (63472 < z) || hasObstruction z)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1.H1 := by
  intro z hz hlo hhi hmod hprime hdvd
  let t := (z-41251)/3
  have hmem : t/100 ∈ List.range 75 := List.mem_range.mpr (by dsimp [t]; omega)
  have hb := List.all_eq_true.mp window _ hmem
  have hzmem : z ∈ List.range' (41251 + 300*(t/100)) 100 3 := by
    apply List.mem_range'.mpr
    exact ⟨t%100, by omega, by dsimp [t]; omega⟩
  have h := List.all_eq_true.mp hb z hzmem
  simp only [decide_eq_true_eq, Bool.or_eq_true, hasObstruction] at h
  rcases h with h | h | ⟨d, hd, hd₂, hdvd' | hdvd'⟩
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)
  · rcases (Nat.dvd_prime hz).mp hdvd' with h | h <;> omega
  · rcases (Nat.dvd_prime hprime).mp hdvd' with h | h <;> omega
