import OMAReductions.R_Erdos1004_erdos_1004_R1

-- Credit: @Oceanswave
/-! Dyadic-scale and integer-exponent bridge (`Erdos1004.erdos_1004.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1.H1 := by
  intro h2 c hc
  let m : ℕ := ⌈c⌉₊
  let d : ℕ := m + 1
  have hd : 1 ≤ d := by omega
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (h2 d hd)
  let K : ℕ := max (max K0 (2 ^ m)) 2
  refine eventually_atTop.mpr ⟨2 ^ K, fun x hx => ?_⟩
  let k : ℕ := Nat.log 2 x
  have hKk : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hx
  have hkK0 : K0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKk
  have hk2m : 2 ^ m ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hKk
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) K) hx
  have h2k_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  obtain ⟨n, hn_le, hrun⟩ := hK0 k hkK0
  refine ⟨n, hn_le.trans h2k_le, ?_⟩
  have hlog_le : Real.log (x : ℝ) ≤ (2 * k : ℝ) := by
    have h1 : Real.log (x : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hx_pos) (by exact_mod_cast hx_lt.le)
    have h2 : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hrpow_le : (Real.log (x : ℝ)) ^ c ≤ ((k ^ d : ℕ) : ℝ) := by
    have h2k_ge1 : (1 : ℝ) ≤ (2 * k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hcm : c ≤ (m : ℝ) := Nat.le_ceil c
    have hstep1 : (Real.log (x : ℝ)) ^ c ≤ (2 * k : ℝ) ^ c :=
      Real.rpow_le_rpow hlog_nonneg hlog_le hc.le
    have hstep2 : (2 * k : ℝ) ^ c ≤ (2 * k : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2k_ge1 hcm
    have hstep3 : (2 * k : ℝ) ^ (m : ℝ) = ((2 ^ m * k ^ m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, mul_pow]
      push_cast; ring
    have hstep4 : 2 ^ m * k ^ m ≤ k ^ d := by
      dsimp only [d]
      rw [pow_succ']
      exact Nat.mul_le_mul_right (k ^ m) hk2m
    have hstep4R : ((2 ^ m * k ^ m : ℕ) : ℝ) ≤ ((k ^ d : ℕ) : ℝ) := by exact_mod_cast hstep4
    linarith
  have hfloor_le : ⌊(Real.log (x : ℝ)) ^ c⌋₊ ≤ k ^ d :=
    Nat.floor_le_of_le hrpow_le
  exact hrun.mono (Set.Icc_subset_Icc_right (Nat.add_le_add_left hfloor_le n))
