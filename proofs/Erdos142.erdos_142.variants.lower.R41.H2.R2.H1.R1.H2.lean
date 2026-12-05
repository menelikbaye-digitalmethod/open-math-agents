import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1.H2 := by
  intro k hk p D _ hD
  let s : ℝ := 1 / (2 * (k : ℝ))
  have hk' : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 0 ≤ 1 - s := by
    dsimp [s]
    have h : 0 < 2 * (k : ℝ) := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith))
  let C : ℝ := D * 4 ^ (1 - s)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop p hs).bound (inv_pos.mpr hC)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_gt_atTop (1 : ℕ)] with N hlogN hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < (N : ℝ) := by positivity
  have hl : 0 < log (N : ℝ) ^ p := Real.rpow_pos_of_pos (Real.log_pos hN') _
  change ‖log (N : ℝ) ^ p‖ ≤ C⁻¹ * ‖(N : ℝ) ^ s‖ at hlogN
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    ← div_eq_inv_mul] at hlogN
  have hbound := (le_div_iff₀ hC).mp hlogN
  let m := N.sqrt + 1
  refine ⟨m, Nat.succ_pos _, Nat.lt_succ_sqrt N, (le_div_iff₀ hl).mpr ?_⟩
  have hm : m * m ≤ 4 * N := by
    have h := Nat.sqrt_le N
    have hpos : 0 < N.sqrt := by exact Nat.sqrt_pos.mpr (by omega)
    dsimp [m]
    nlinarith [Nat.mul_le_mul_left N.sqrt (show 1 ≤ N.sqrt by omega)]
  have hm' : (m : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
    rw [sq]
    exact_mod_cast hm
  have hexp : 2 - 1 / (k : ℝ) = 2 * (1 - s) := by
    dsimp [s]
    ring
  calc
    D * (m : ℝ) ^ (2 - 1 / (k : ℝ)) * log (N : ℝ) ^ p
        ≤ D * (4 * (N : ℝ)) ^ (1 - s) * log (N : ℝ) ^ p := by
          rw [hexp, Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)), Real.rpow_two]
          gcongr
    _ = (log (N : ℝ) ^ p * C) * (N : ℝ) ^ (1 - s) := by
          rw [Real.mul_rpow (by norm_num) hx.le]
          dsimp [C]
          ring
    _ ≤ (N : ℝ) ^ s * (N : ℝ) ^ (1 - s) := by gcongr
    _ = N := by rw [← Real.rpow_add hx]; simp
