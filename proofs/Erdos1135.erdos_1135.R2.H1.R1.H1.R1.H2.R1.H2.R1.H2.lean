import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-! Both subclasses are 1135 modulo 8192, so one affine iterate covers them. -/

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n _ h
  let T (m : ℕ) := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
  refine ⟨13, ?_⟩
  change T^[13] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hr : n % 8192 = 1135 := by
    rw [← Nat.mod_mod_of_dvd n (by decide : 8192 ∣ 16384)]
    rcases h with h | h <;> rw [h]
  obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine
    T (fun _ => rfl) 13 1135
  have base : T^[13] 1135 = 910 := by dsimp only [T]; decide
  have next : T^[13] (2 ^ 13 * 1 + 1135) = 7471 := by dsimp only [T]; decide
  have slope : a = 6561 := by have := ha 1; omega
  have step := ha (n / 8192)
  rw [show 2 ^ 13 * (n / 8192) + 1135 = n by omega, slope, base] at step
  omega
