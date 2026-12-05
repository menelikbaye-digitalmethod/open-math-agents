import OMAReductions.R_Green9_green_9_iii_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green9_green_9_iii_R1.H1 := by
  rintro ⟨k, C, N₀, hk, hb⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  set r : ℕ := (Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 with hr
  set Y : ℝ := (5 : ℝ) ^ n with hY
  have hYp : 0 < Y := by positivity
  have hb' : (r : ℝ) ^ k * Y ≤ (C : ℝ) ^ k * Y ^ k := by
    rw [hY]; exact_mod_cast hb n hn
  set a : ℝ := 1 - 1 / (k : ℝ) with ha
  have e : (Y ^ a) ^ k * Y = Y ^ k := by
    rw [← Real.rpow_natCast (Y ^ a), ← Real.rpow_mul hYp.le]
    nth_rewrite 2 [← Real.rpow_one Y]
    rw [← Real.rpow_add hYp, ← Real.rpow_natCast Y k]
    congr 1
    rw [ha]; field_simp; try ring
  have hroot : (r : ℝ) ≤ (C : ℝ) * Y ^ a := by
    by_contra h
    push_neg at h
    have h2 := pow_lt_pow_left₀ h (by positivity) (by omega : k ≠ 0)
    have h3 := mul_lt_mul_of_pos_right h2 hYp
    rw [mul_pow, mul_assoc, e] at h3
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hYp.le _)]
  exact hroot
