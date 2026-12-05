import OMAStatements.S_mo_275775
import Mathlib

open Real Filter
open scoped Topology
open OMA.S_mo_275775

private lemma power_eq_four_mul_exp (m : ℕ) :
    power m = 4 * exp (-(6 * log 4 / ((m : ℝ) * (m + 1)))) := by
  unfold power charge
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : log 4 * (1 - 6 / ((m : ℝ) * (m + 1))) =
      log 4 + -(6 * log 4 / ((m : ℝ) * (m + 1))) := by ring
  rw [h, exp_add, exp_log (by norm_num : (0 : ℝ) < 4)]

private lemma exp_neg_ge_one_sub (u : ℝ) : 1 - u ≤ exp (-u) := by
  linarith [add_one_le_exp (-u)]

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - exp (-x))
      (-1 + t + exp (-t)) t := fun t => by
    have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have h := (ha.add hb).sub h2
    have heq : (0 - 1) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 - exp (-t) * (-1) =
        -1 + t + exp (-t) := by norm_num
    rwa [heq] at h
  have hmono : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - exp (-x)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hf t).deriv]
        linarith [add_one_le_exp (-t)])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [neg_zero, exp_zero] at h0
  linarith

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun x : ℝ => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (-exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    have h := h1.sub ((ha.add hb).sub hc)
    have heq : exp (-t) * (-1) - ((0 - 1) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 -
        ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) = -exp (-t) + 1 - t + t ^ 2 / 2 := by
      norm_num; ring
    rwa [heq] at h
  have hmono : MonotoneOn (fun x : ℝ => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [exp_neg_le_quad ht0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [neg_zero, exp_zero] at h0
  linarith

private lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ cos u := by
  have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ => cos x - (1 - x ^ 2 / 2))
      (-sin t + t) t := fun t => by
    have h1 : HasDerivAt cos (-sin t) t := hasDerivAt_cos t
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2)
        (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h := h1.sub h2
    have heq : -sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -sin t + t := by
      norm_num
    rwa [heq] at h
  have hmono : MonotoneOn (fun x : ℝ => cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [sin_le ht0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [cos_zero] at h0
  linarith

private lemma sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ sin u := by
  have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ => sin x - (x - x ^ 3 / 6))
      (cos t - (1 - t ^ 2 / 2)) t := fun t => by
    have h1 : HasDerivAt sin (cos t) t := hasDerivAt_sin t
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6)
        (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
    have h := h1.sub h2
    have heq : cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) = cos t - (1 - t ^ 2 / 2) := by
      norm_num; ring
    rwa [heq] at h
  have hmono : MonotoneOn (fun x : ℝ => sin x - (x - x ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [one_sub_sq_div_two_le_cos ht0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [sin_zero] at h0
  linarith

private lemma cos_le_quartic {u : ℝ} (hu : 0 ≤ u) :
    cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x)
      (-t + t ^ 3 / 6 + sin t) t := fun t => by
    have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2)
        (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have hb : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24) t :=
      (hasDerivAt_pow 4 t).div_const 24
    have h2 : HasDerivAt cos (-sin t) t := hasDerivAt_cos t
    have h := (ha.add hb).sub h2
    have heq : (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
        (-sin t) = -t + t ^ 3 / 6 + sin t := by
      norm_num; ring
    rwa [heq] at h
  have hmono : MonotoneOn (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [sub_cube_div_six_le_sin ht0])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [cos_zero] at h0
  linarith

private lemma one_sub_sq_le_cos_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 ≤ cos x ^ 2 := by
  have h := one_sub_sq_div_two_le_cos (by linarith : 0 ≤ 2 * x)
  have h2 := cos_two_mul x
  nlinarith

private lemma cos_sq_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ^ 2 ≤ 1 - x ^ 2 + x ^ 4 / 3 := by
  have h := cos_le_quartic (by linarith : 0 ≤ 2 * x)
  have h2 := cos_two_mul x
  nlinarith

private lemma berahaNext_eq_power_two : berahaNext 2 = power 2 := by
  unfold berahaNext power charge
  have h1 : (1 : ℝ) - 6 / ((2 : ℕ) * ((2 : ℕ) + 1)) = 0 := by norm_num
  have h2 : π / ((2 : ℕ) + 1) = π / 3 := by norm_num
  rw [h1, h2, rpow_zero, cos_pi_div_three]
  norm_num

private lemma berahaNext_eq_power_three : berahaNext 3 = power 3 := by
  unfold berahaNext power charge
  have h1 : (1 : ℝ) - 6 / ((3 : ℕ) * ((3 : ℕ) + 1)) = 1 / 2 := by norm_num
  have h2 : π / ((3 : ℕ) + 1) = π / 4 := by norm_num
  have h3 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← sqrt_eq_rpow]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h1, h2, h3, cos_pi_div_four, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma pi_sq_bounds : (9.8690 : ℝ) < π ^ 2 ∧ π ^ 2 < 9.8697 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  constructor <;> nlinarith

private lemma pi_four_bounds : (97.397 : ℝ) < π ^ 4 ∧ π ^ 4 < 97.411 := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have h4 : π ^ 4 = (π ^ 2) ^ 2 := by ring
  rw [h4]
  constructor <;> nlinarith

private lemma log_four_bounds : (1.38628 : ℝ) < log 4 ∧ log 4 < 1.38630 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  rw [Real.log_four_eq]
  constructor <;> linarith

private lemma log_four_sq_bounds : (1.92177 : ℝ) < (log 4) ^ 2 ∧ (log 4) ^ 2 < 1.92183 := by
  obtain ⟨h1, h2⟩ := log_four_bounds
  constructor <;> nlinarith

private lemma log_four_cube_bounds : (2.6641 : ℝ) < (log 4) ^ 3 ∧ (log 4) ^ 3 < 2.6643 := by
  obtain ⟨h1, h2⟩ := log_four_bounds
  obtain ⟨h3, h4⟩ := log_four_sq_bounds
  have h5 : (log 4) ^ 3 = (log 4) ^ 2 * log 4 := by ring
  rw [h5]
  constructor <;> nlinarith

private lemma berahaNext_lt_power_of_ge_four {m : ℕ} (hm : 4 ≤ m) :
    berahaNext m < power m := by
  rw [power_eq_four_mul_exp]
  unfold berahaNext
  suffices h : cos (π / ((m : ℝ) + 1)) ^ 2 < exp (-(6 * log 4 / ((m : ℝ) * (m + 1)))) by
    linarith
  set x : ℝ := π / ((m : ℝ) + 1)
  set t : ℝ := 6 * log 4 / ((m : ℝ) * (m + 1))
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ x := div_nonneg (le_of_lt pi_pos) (le_of_lt hm1_pos)
  have hlog4_pos : 0 < log 4 := by linarith [log_four_bounds.1]
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (by positivity)
  have hcos : cos x ^ 2 ≤ 1 - x ^ 2 + x ^ 4 / 3 := cos_sq_le_quartic hx0
  obtain ⟨hpi2_lo, hpi2_hi⟩ := pi_sq_bounds
  obtain ⟨hpi4_lo, hpi4_hi⟩ := pi_four_bounds
  obtain ⟨hl_lo, hl_hi⟩ := log_four_bounds
  obtain ⟨hl2_lo, hl2_hi⟩ := log_four_sq_bounds
  obtain ⟨hl3_lo, hl3_hi⟩ := log_four_cube_bounds
  by_cases h8 : m < 8
  · have hexp : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := exp_neg_ge_cubic ht0
    suffices hstrict : 1 - (π / ((m : ℝ) + 1)) ^ 2 + (π / ((m : ℝ) + 1)) ^ 4 / 3 <
        1 - 6 * log 4 / ((m : ℝ) * (m + 1)) +
        (6 * log 4 / ((m : ℝ) * (m + 1))) ^ 2 / 2 -
        (6 * log 4 / ((m : ℝ) * (m + 1))) ^ 3 / 6 by
      linarith
    interval_cases m <;>
    · norm_num
      ring_nf
      linarith
  · have h8' : 8 ≤ m := by omega
    have hexp : 1 - t ≤ exp (-t) := exp_neg_ge_one_sub t
    suffices hstrict : 1 - x ^ 2 + x ^ 4 / 3 < 1 - t by linarith
    have hdenom : 0 < 3 * (m : ℝ) * ((m : ℝ) + 1) ^ 4 := by positivity
    suffices hnum :
        0 < 3 * π ^ 2 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 -
            18 * log 4 * ((m : ℝ) + 1) ^ 3 - π ^ 4 * (m : ℝ) by
      have hdiff : (1 - t) - (1 - x ^ 2 + x ^ 4 / 3) =
          (3 * π ^ 2 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 -
            18 * log 4 * ((m : ℝ) + 1) ^ 3 - π ^ 4 * (m : ℝ)) /
          (3 * (m : ℝ) * ((m : ℝ) + 1) ^ 4) := by
        simp only [x, t]
        field_simp
        ring
      have : 0 < (1 - t) - (1 - x ^ 2 + x ^ 4 / 3) := by
        rw [hdiff]
        exact div_pos hnum hdenom
      linarith
    set s : ℝ := (m : ℝ) - 8
    have hs : 0 ≤ s := by
      have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8'
      linarith
    have hm_eq : (m : ℝ) = s + 8 := by ring
    rw [hm_eq]
    have hpoly :
        3 * π ^ 2 * (s + 8) * (s + 8 + 1) ^ 2 -
          18 * log 4 * (s + 8 + 1) ^ 3 - π ^ 4 * (s + 8) =
        (3 * π ^ 2 - 18 * log 4) * s ^ 3 +
          (78 * π ^ 2 - 486 * log 4) * s ^ 2 +
          (675 * π ^ 2 - 4374 * log 4 - π ^ 4) * s +
          (1944 * π ^ 2 - 13122 * log 4 - 8 * π ^ 4) := by ring
    rw [hpoly]
    have c3 : 0 < 3 * π ^ 2 - 18 * log 4 := by linarith
    have c2 : 0 < 78 * π ^ 2 - 486 * log 4 := by linarith
    have c1 : 0 < 675 * π ^ 2 - 4374 * log 4 - π ^ 4 := by linarith
    have c0 : 0 < 1944 * π ^ 2 - 13122 * log 4 - 8 * π ^ 4 := by linarith
    positivity

private lemma tendsto_nat_div_add_one :
    Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h1
  rw [sub_zero] at h2
  refine h2.congr (fun m => ?_)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma tendsto_one_div_nat :
    Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  constructor
  · intro m hm
    by_cases h2 : m = 2
    · subst h2
      exact ⟨le_of_eq berahaNext_eq_power_two, ⟨fun _ => Or.inl rfl, fun _ => berahaNext_eq_power_two⟩⟩
    · by_cases h3 : m = 3
      · subst h3
        exact ⟨le_of_eq berahaNext_eq_power_three, ⟨fun _ => Or.inr rfl, fun _ => berahaNext_eq_power_three⟩⟩
      · have h4 : 4 ≤ m := by omega
        have hlt := berahaNext_lt_power_of_ge_four h4
        exact ⟨le_of_lt hlt, ⟨fun heq => absurd heq (ne_of_lt hlt), fun h => by omega⟩⟩
  · let L : ℕ → ℝ := fun m =>
      4 * (π ^ 2 * ((m : ℝ) / ((m : ℝ) + 1)) - 6 * log 4 -
        π ^ 4 / 3 * (((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1))))
    let U : ℕ → ℝ := fun m =>
      4 * (π ^ 2 * ((m : ℝ) / ((m : ℝ) + 1)) - 6 * log 4 +
        (6 * log 4) ^ 2 / 2 * ((1 / (m : ℝ)) * (1 / ((m : ℝ) + 1))))
    have hL_lim : Tendsto L atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
      have h1 := tendsto_nat_div_add_one
      have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmain : Tendsto L atTop
          (𝓝 (4 * (π ^ 2 * 1 - 6 * log 4 - π ^ 4 / 3 * (1 * 0 * 0)))) :=
        tendsto_const_nhds.mul
          (((tendsto_const_nhds.mul h1).sub tendsto_const_nhds).sub
            (tendsto_const_nhds.mul ((h1.mul h2).mul h2)))
      simpa using hmain
    have hU_lim : Tendsto U atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
      have h1 := tendsto_nat_div_add_one
      have h2 := tendsto_one_div_nat
      have h3 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmain : Tendsto U atTop
          (𝓝 (4 * (π ^ 2 * 1 - 6 * log 4 + (6 * log 4) ^ 2 / 2 * (0 * 0)))) :=
        tendsto_const_nhds.mul
          (((tendsto_const_nhds.mul h1).sub tendsto_const_nhds).add
            (tendsto_const_nhds.mul (h2.mul h3)))
      simpa using hmain
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [power_eq_four_mul_exp]
      unfold berahaNext
      set x : ℝ := π / ((m : ℝ) + 1)
      set t : ℝ := 6 * log 4 / ((m : ℝ) * (m + 1))
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx0 : 0 ≤ x := div_nonneg (le_of_lt pi_pos) (le_of_lt hm1_pos)
      have hcos : cos x ^ 2 ≤ 1 - x ^ 2 + x ^ 4 / 3 := cos_sq_le_quartic hx0
      have hexp : 1 - t ≤ exp (-t) := exp_neg_ge_one_sub t
      have hstep : 1 - t - (1 - x ^ 2 + x ^ 4 / 3) ≤ exp (-t) - cos x ^ 2 := by linarith
      have hmul : 0 ≤ 4 * ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
      have hineq := mul_le_mul_of_nonneg_left hstep hmul
      have hL_eq : L m = 4 * ((m : ℝ) * ((m : ℝ) + 1)) * (1 - t - (1 - x ^ 2 + x ^ 4 / 3)) := by
        simp only [L, x, t]
        field_simp
        ring
      have hR_eq : (m : ℝ) * ((m : ℝ) + 1) * (4 * exp (-t) - 4 * cos x ^ 2) =
          4 * ((m : ℝ) * ((m : ℝ) + 1)) * (exp (-t) - cos x ^ 2) := by ring
      rw [hL_eq, hR_eq]
      exact hineq
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [power_eq_four_mul_exp]
      unfold berahaNext
      set x : ℝ := π / ((m : ℝ) + 1)
      set t : ℝ := 6 * log 4 / ((m : ℝ) * (m + 1))
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx0 : 0 ≤ x := div_nonneg (le_of_lt pi_pos) (le_of_lt hm1_pos)
      have hlog4_pos : 0 < log 4 := by linarith [log_four_bounds.1]
      have ht0 : 0 ≤ t := div_nonneg (by positivity) (by positivity)
      have hcos : 1 - x ^ 2 ≤ cos x ^ 2 := one_sub_sq_le_cos_sq hx0
      have hexp : exp (-t) ≤ 1 - t + t ^ 2 / 2 := exp_neg_le_quad ht0
      have hstep : exp (-t) - cos x ^ 2 ≤ (1 - t + t ^ 2 / 2) - (1 - x ^ 2) := by linarith
      have hmul : 0 ≤ 4 * ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
      have hineq := mul_le_mul_of_nonneg_left hstep hmul
      have hU_eq : U m = 4 * ((m : ℝ) * ((m : ℝ) + 1)) * ((1 - t + t ^ 2 / 2) - (1 - x ^ 2)) := by
        simp only [U, x, t]
        field_simp
        ring
      have hR_eq : (m : ℝ) * ((m : ℝ) + 1) * (4 * exp (-t) - 4 * cos x ^ 2) =
          4 * ((m : ℝ) * ((m : ℝ) + 1)) * (exp (-t) - cos x ^ 2) := by ring
      rw [hU_eq, hR_eq]
      exact hineq
