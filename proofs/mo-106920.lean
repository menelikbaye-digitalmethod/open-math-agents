import OMAStatements.S_mo_106920
import Mathlib

open OMA.S_mo_106920 in
lemma OMA.w_eq (a m : ℝ) : irlsWeight (fun r : ℝ => r ^ 4) a m = 4 * (a - m) ^ 2 := by
  unfold irlsWeight
  have hd : deriv (fun r : ℝ => r ^ 4) |a - m| = 4 * |a - m| ^ 3 := by
    simp
  rw [hd]
  rcases eq_or_ne (a - m) 0 with h | h
  · rw [h]; simp
  · have h' : |a - m| ≠ 0 := abs_ne_zero.mpr h
    field_simp
    rw [← sq_abs (a - m)]

open OMA.S_mo_106920 in
lemma OMA.step_eq (m : ℝ) :
    irlsStep (fun r : ℝ => r ^ 4) ![-1, 1] m = -2 * m / (1 + m ^ 2) := by
  unfold irlsStep
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [OMA.w_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (4 * (-1 - m) ^ 2 + 4 * (1 - m) ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg m]
  have h2 : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_106920.main := by
  refine ⟨fun r : ℝ => r ^ 4, ?_, ?_, ?_, ![-1, 1], ?_⟩
  · exact Even.convexOn_pow (by decide)
  · exact differentiable_pow 4
  · intro a ha b _ hab
    exact pow_le_pow_left₀ ha hab 4
  intro m hrec h0 hcrit
  have hstep : ∀ k, m (k + 1) = -2 * m k / (1 + m k ^ 2) := by
    intro k; rw [hrec k, OMA.step_eq]
  have hm0 : m 0 ≠ 0 := by
    intro h
    apply hcrit
    rw [Fin.sum_univ_two]
    simp only [OMA.w_eq, Matrix.cons_val_zero, Matrix.cons_val_one, h]
    norm_num
  have hne1 : m 0 ≠ 1 := by simpa using h0 1
  have hneg1 : m 0 ≠ -1 := by simpa using h0 0
  -- the iterates never hit 0, 1 or -1
  have hall : ∀ k, m k ≠ 0 ∧ m k ≠ 1 ∧ m k ≠ -1 := by
    intro k
    induction k with
    | zero => exact ⟨hm0, hne1, hneg1⟩
    | succ k ih =>
      obtain ⟨a, b, c⟩ := ih
      have hpos : (0 : ℝ) < 1 + m k ^ 2 := by positivity
      rw [hstep k]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        rw [div_eq_zero_iff] at h
        rcases h with h | h
        · apply a; linarith
        · linarith
      · intro h
        rw [div_eq_iff hpos.ne'] at h
        have : (m k + 1) ^ 2 = 0 := by nlinarith
        apply c
        have := pow_eq_zero_iff (two_ne_zero) |>.mp this
        linarith
      · intro h
        rw [div_eq_iff hpos.ne'] at h
        have : (m k - 1) ^ 2 = 0 := by nlinarith
        apply b
        have := pow_eq_zero_iff (two_ne_zero) |>.mp this
        linarith
  refine ⟨?_, ?_⟩
  · intro k i
    obtain ⟨a, b, c⟩ := hall k
    rw [OMA.w_eq]
    have : ((![-1, 1] : Fin 2 → ℝ) i - m k) ≠ 0 := by
      fin_cases i
      · intro h
        simp at h
        apply c; linarith
      · intro h
        simp at h
        apply b; linarith
    positivity
  · rintro ⟨L, hL⟩
    -- the limit must be 0, since consecutive iterates have opposite signs
    have hL1 : Filter.Tendsto (fun k => m (k + 1)) Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    have hprod : Filter.Tendsto (fun k => m k * m (k + 1)) Filter.atTop (nhds (L * L)) :=
      hL.mul hL1
    have hle : L * L ≤ 0 := by
      refine le_of_tendsto' hprod ?_
      intro k
      rw [hstep k]
      have hpos : (0 : ℝ) < 1 + m k ^ 2 := by positivity
      have : m k * (-2 * m k / (1 + m k ^ 2)) = -(2 * m k ^ 2 / (1 + m k ^ 2)) := by
        field_simp
      rw [this]
      have : 0 ≤ 2 * m k ^ 2 / (1 + m k ^ 2) := by positivity
      linarith
    have hLz : L = 0 := by nlinarith [mul_self_nonneg L]
    -- but the absolute values stay above |m 1| > 0
    have habs1 : ∀ k, |m (k + 1)| ≤ 1 := by
      intro k
      have hpos : (0 : ℝ) < 1 + m k ^ 2 := by positivity
      rw [hstep k, abs_le]
      constructor
      · rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg (m k - 1)]
      · rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (m k + 1)]
    have hmono : ∀ k, |m (k + 1)| ≤ |m (k + 2)| := by
      intro k
      have hpos : (0 : ℝ) < 1 + m (k + 1) ^ 2 := by positivity
      have h1 := habs1 k
      have hsq : m (k + 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (m (k + 1))]
      rw [hstep (k + 1), abs_div, abs_of_pos hpos, le_div_iff₀ hpos, abs_mul]
      have : |(-2 : ℝ)| = 2 := by norm_num
      rw [this]
      nlinarith [abs_nonneg (m (k + 1))]
    have hlow : ∀ k, |m 1| ≤ |m (k + 1)| := by
      intro k
      induction k with
      | zero => exact le_refl _
      | succ k ih => exact ih.trans (hmono k)
    have habsL : Filter.Tendsto (fun k => |m (k + 1)|) Filter.atTop (nhds |L|) := hL1.abs
    have hge : |m 1| ≤ |L| := ge_of_tendsto' habsL hlow
    rw [hLz, abs_zero] at hge
    have : m 1 = 0 := abs_eq_zero.mp (le_antisymm hge (abs_nonneg _))
    exact (hall 1).1 this
