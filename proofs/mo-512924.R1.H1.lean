import OMAReductions.R_mo_512924_R1
-- Step mo-512924.R1.H1: hypothesis H1 of reduction mo-512924.R1
-- Credit: @muhuuh

open Filter

theorem OMA.solution : OMA.R_mo_512924_R1.H1 := by
  intro h p _
  obtain ⟨hA, hB, hC⟩ := h p
  refine ⟨hA, ?_, hB, hC⟩
  intro ε hε
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ppos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp0 : (p : ℝ) ≠ 0 := ppos.ne'
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ((p : ℝ) * ε))
  filter_upwards [eventually_gt_atTop M] with n hn G hG
  have key := hA G hG
  rw [Fintype.card_fin] at key
  have keyR : (p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ) ≤ ((p : ℝ) - 1) * n + 2 := by
    have h1 : ((p * OMA.S_mo_512924.nullity p G : ℕ) : ℝ) ≤ (((p - 1) * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast key
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h1
    linarith
  have hnR : (M : ℝ) < n := by exact_mod_cast hn
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have npos : (0 : ℝ) < n := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) * ε := mul_pos ppos hε
  have h2 : 2 < (p : ℝ) * ε * n := by
    have h3 : 2 / ((p : ℝ) * ε) < n := hM.trans hnR
    rw [div_lt_iff₀ hpe] at h3
    linarith
  rw [div_le_iff₀ npos]
  apply le_of_mul_le_mul_left _ ppos
  have e1 : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel hp0
  have e2 : (p : ℝ) * ((1 - 1 / p + ε) * n) = (p - 1) * n + p * ε * n := by
    have e3 : (p : ℝ) * ((1 - 1 / p + ε) * n) = (p - p * (1 / p) + p * ε) * n := by ring
    rw [e3, e1]
    ring
  rw [e2]
  linarith
