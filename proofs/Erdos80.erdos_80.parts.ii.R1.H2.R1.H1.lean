import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

/-! The exponential order bound yields a logarithmic lower bound on the minimum book size. -/

open Erdos80 Filter SimpleGraph Asymptotics

theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  classical
  intro h c hc hc'
  obtain ⟨M, _, hM⟩ := h c hc hc'
  refine isBigO_iff.mpr ⟨(M : ℝ) * Real.log 2, ?_⟩
  filter_upwards [hM, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  obtain ⟨⟨G, d, hG⟩, hbound⟩ := hn
  have hs : Set.Nonempty {m : ℕ | ∃ G : SimpleGraph (Fin n),
      Admissible c G ∧ bookNumber G = m} := by
    refine ⟨_, G, ?_, rfl⟩
    convert hG using 1
  obtain ⟨F, hF, hmin⟩ : ∃ F : SimpleGraph (Fin n),
      Admissible c F ∧ bookNumber F = f c n := Nat.sInf_mem hs
  have hb := hbound F hF
  rw [hmin] at hb
  have hr : (n : ℝ) ≤ (2 : ℝ) ^ (M * f c n) := by exact_mod_cast hb.le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hn') hr
  rw [Real.log_pow, Nat.cast_mul] at hl
  change ‖Real.log n‖ ≤ (M : ℝ) * Real.log 2 * ‖(f c n : ℝ)‖
  rw [Real.norm_of_nonneg (Real.log_nonneg hn'), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simpa only [mul_right_comm] using hl
