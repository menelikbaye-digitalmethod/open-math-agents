import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1

-- Credit: @The-Little-Bee
open Filter Chebyshev

/-- At any admissible endpoint, the sixteenth power of the higher-prime-power
error is O(n^8). One additional power of n absorbs its constant. -/
theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H2 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  let B : ℝ := |C| ^ 16 * 2 ^ 8
  filter_upwards [eventually_ge_atTop (⌈B⌉₊), eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro h hlen
  have hle : h ≤ n := by
    apply le_of_not_gt
    intro hlt
    have h8 : n ^ 8 < h ^ 8 := Nat.pow_lt_pow_left hlt (by decide)
    exact (not_lt_of_ge (hlen.trans (Nat.pow_le_pow_right hn1 (by decide : 5 ≤ 8)))) h8
  have hsum : ((n + h : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (by omega : n + h ≤ 2 * n)
  have hB : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hn)
  have herr : 0 ≤ psi (n + h : ℕ) - theta (n + h : ℕ) :=
    sub_nonneg.mpr (theta_le_psi _)
  have hbound : psi (n + h : ℕ) - theta (n + h : ℕ) ≤ |C| * Real.sqrt (n + h : ℕ) :=
    (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  have hsqrt : Real.sqrt (n + h : ℕ) ^ 16 = ((n + h : ℕ) : ℝ) ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  calc
    (psi (n + h : ℕ) - theta (n + h : ℕ)) ^ 16
        ≤ (|C| * Real.sqrt (n + h : ℕ)) ^ 16 := pow_le_pow_left₀ herr hbound _
    _ = |C| ^ 16 * ((n + h : ℕ) : ℝ) ^ 8 := by rw [mul_pow, hsqrt]
    _ ≤ |C| ^ 16 * (2 * (n : ℝ)) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 8) (by positivity)
    _ = B * (n : ℝ) ^ 8 := by dsimp [B]; ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (n : ℝ) ^ 9 := by ring
