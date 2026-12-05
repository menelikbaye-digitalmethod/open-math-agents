import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1.H2 := by
  intro N k x d hd hdM hr
  obtain ⟨r, hrd⟩ : ∃ r : ℕ → ℕ, ∀ i, r i = (x + i * d) % (4 * N) := ⟨_, fun _ => rfl⟩
  simp only [← hrd, Finset.mem_Icc] at hr ⊢
  have step : ∀ i, r (i + 1) = r i + d ∨ r (i + 1) + 4 * N = r i + d := by
    intro i
    have hlt : r i < 4 * N := by rw [hrd]; exact Nat.mod_lt _ (by omega)
    have h1 : r (i + 1) = (r i + d) % (4 * N) := by
      rw [hrd, hrd, show x + (i + 1) * d = (x + i * d) + d by ring, Nat.add_mod,
        Nat.mod_eq_of_lt hdM]
    rw [h1]
    by_cases hc : r i + d < 4 * N
    · left; exact Nat.mod_eq_of_lt hc
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hk : k ≤ 1
  · refine ⟨r 0, 1, one_pos, fun i hi => ⟨0, by omega, ?_⟩⟩
    have : i = 0 := by omega
    subst this; simp
  have h0 := hr 0 (by omega)
  have h1 := hr 1 (by omega)
  rcases step 0 with h | h <;> simp only [zero_add] at h
  · have cl : ∀ i, i < k → r i = r 0 + i * d := by
      intro i
      induction i with
      | zero => intro; simp
      | succ i ih =>
        intro hi
        have hb := hr (i + 1) hi
        have hb' := hr i (by omega)
        rcases step i with h' | h'
        · rw [h', ih (by omega)]; ring
        · omega
    exact ⟨r 0, d, hd, fun i hi => ⟨i, hi, (cl i hi).symm⟩⟩
  · have cl : ∀ i, i < k → r i + i * (4 * N - d) = r 0 := by
      intro i
      induction i with
      | zero => intro; simp
      | succ i ih =>
        intro hi
        have hb := hr (i + 1) hi
        have hb' := hr i (by omega)
        have := ih (by omega)
        rw [Nat.succ_mul]
        rcases step i with h' | h'
        · omega
        · omega
    refine ⟨r (k - 1), 4 * N - d, by omega, fun i hi => ⟨k - 1 - i, by omega, ?_⟩⟩
    have e1 := cl (k - 1) (by omega)
    have e2 := cl (k - 1 - i) (by omega)
    have e3 : (k - 1 - i) * (4 * N - d) + i * (4 * N - d) = (k - 1) * (4 * N - d) := by
      rw [← add_mul]; congr 1; omega
    omega
