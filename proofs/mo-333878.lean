import OMAStatements.S_mo_333878
import Mathlib

namespace OMA.P333878

open Real

noncomputable def g (t : ℝ) : ℝ := 1 - cos (4 * t)

noncomputable def φ0 (t : ℝ) : ℝ := if t ≤ π then 0 else g t

noncomputable def d (t : ℝ) : ℝ := if t ≤ π then 0 else 4 * sin (4 * t)

theorem g_pi : g π = 0 := by
  have : cos (4 * π) = 1 := by
    rw [show 4 * π = ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring]
    exact cos_nat_mul_two_pi 2
  simp [g, this]

theorem sin_four_pi : sin (4 * π) = 0 := by
  rw [show 4 * π = ((4 : ℤ) : ℝ) * π by push_cast; ring]
  exact sin_int_mul_pi 4

theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (4 * sin (4 * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have h2 := h1.cos
  have h3 := h2.const_sub (1 : ℝ)
  have e : -(-sin (4 * t) * 4) = 4 * sin (4 * t) := by ring
  rw [e] at h3
  exact h3

theorem φ0_eq_g {t : ℝ} (ht : π ≤ t) : φ0 t = g t := by
  unfold φ0
  split_ifs with h
  · have : t = π := le_antisymm h ht
    rw [this, g_pi]
  · rfl

theorem hasDerivAt_φ0 (t : ℝ) : HasDerivAt φ0 (d t) t := by
  rcases lt_trichotomy t π with h | h | h
  · have hd : d t = 0 := by simp [d, h.le]
    rw [hd]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [φ0, (Set.mem_Iio.mp hx).le]
  · subst h
    have hd : d π = 0 := by simp [d]
    rw [hd]
    have hL : HasDerivWithinAt φ0 0 (Set.Iic π) π := by
      apply (hasDerivAt_const π (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        simp [φ0, Set.mem_Iic.mp hx]
      · simp [φ0]
    have hR : HasDerivWithinAt φ0 0 (Set.Ici π) π := by
      have := (hasDerivAt_g π).hasDerivWithinAt (s := Set.Ici π)
      rw [sin_four_pi, mul_zero] at this
      apply this.congr
      · intro x hx
        exact φ0_eq_g (Set.mem_Ici.mp hx)
      · exact φ0_eq_g le_rfl
    have := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hd : d t = 4 * sin (4 * t) := by simp [d, not_le.mpr h]
    rw [hd]
    apply (hasDerivAt_g t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact φ0_eq_g (Set.mem_Ioi.mp hx).le

theorem continuous_d : Continuous d := by
  unfold d
  apply Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
  intro x hx
  rw [show x = π from hx, sin_four_pi, mul_zero]

theorem contDiff_φ0 : ContDiff ℝ 1 φ0 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_φ0 t).differentiableAt, ?_⟩
  have : deriv φ0 = d := funext fun t => (hasDerivAt_φ0 t).deriv
  rw [this]
  exact continuous_d

theorem continuous_φ0 : Continuous φ0 := contDiff_φ0.continuous

theorem contDiff_θ : ContDiff ℝ 1 (fun t : ℝ => 2 * t) := by fun_prop

noncomputable def H (lam : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((g t : ℝ) : ℂ)))

theorem H_shift (lam t : ℝ) : H lam (t + π / 2) = - H lam t := by
  have hc : g (t + π / 2) = g t := by
    unfold g
    rw [show 4 * (t + π / 2) = 4 * t + 2 * π by ring, cos_add_two_pi]
  unfold H
  rw [hc]
  have : Complex.I * (((2 * (t + π / 2) : ℝ) : ℂ) + (lam : ℂ) * ((g t : ℝ) : ℂ)) =
      Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((g t : ℝ) : ℂ)) + π * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem continuous_H (lam : ℝ) : Continuous (H lam) := by
  unfold H g
  fun_prop

theorem integral_H (lam : ℝ) : (∫ t in π..2 * π, H lam t) = 0 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (H lam) MeasureTheory.volume a b :=
    fun a b => (continuous_H lam).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi π (3 * π / 2)) (hi (3 * π / 2) (2 * π))]
  have h2 : (∫ t in (3 * π / 2)..2 * π, H lam t) = ∫ t in π..3 * π / 2, H lam (t + π / 2) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [h2]
  simp only [H_shift, intervalIntegral.integral_neg]
  ring

theorem integral_first : (∫ t in (0 : ℝ)..π, Complex.exp ((2 * Complex.I) * (t : ℂ))) = 0 := by
  rw [integral_exp_mul_complex (by simp)]
  have : (2 * Complex.I) * (π : ℂ) = 2 * π * Complex.I := by ring
  rw [this, Complex.exp_two_pi_mul_I]
  simp

theorem integral_all (lam : ℝ) : (∫ t in (0 : ℝ)..2 * π,
    Complex.exp (Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((φ0 t : ℝ) : ℂ)))) = 0 := by
  have hc : Continuous (fun t : ℝ =>
      Complex.exp (Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((φ0 t : ℝ) : ℂ)))) := by
    have := continuous_φ0
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2 * π))]
  have e1 : (∫ t in (0 : ℝ)..π,
      Complex.exp (Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((φ0 t : ℝ) : ℂ)))) =
      ∫ t in (0 : ℝ)..π, Complex.exp ((2 * Complex.I) * (t : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le pi_pos.le] at ht
    have : φ0 t = 0 := by simp [φ0, ht.2]
    simp only [this]
    push_cast
    ring_nf
  have e2 : (∫ t in π..2 * π,
      Complex.exp (Complex.I * (((2 * t : ℝ) : ℂ) + (lam : ℂ) * ((φ0 t : ℝ) : ℂ)))) =
      ∫ t in π..2 * π, H lam t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at ht
    simp only [H, φ0_eq_g ht.1]
  rw [e1, e2, integral_first, integral_H]
  simp

theorem not_periodic (l : ℕ) (hl : 2 ≤ l) : ∃ t : ℝ, t ∈ Set.Icc 0 (2 * π) ∧
    t + 2 * π / l ∈ Set.Icc 0 (2 * π) ∧ φ0 (t + 2 * π / l) ≠ φ0 t := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  set p := 2 * π / l with hp
  have hp0 : 0 < p := by positivity
  have hpπ : p ≤ π := by
    rw [hp, div_le_iff₀ (by linarith)]
    nlinarith [pi_pos]
  refine ⟨π - 7 * p / 8, ⟨by linarith, by linarith [pi_pos]⟩,
    ⟨by linarith, by linarith [pi_pos]⟩, ?_⟩
  have h1 : φ0 (π - 7 * p / 8) = 0 := by
    simp only [φ0]
    rw [if_pos (by linarith)]
  have h2 : φ0 (π - 7 * p / 8 + p) = 1 - cos (p / 2) := by
    rw [φ0_eq_g (by linarith)]
    unfold g
    rw [show 4 * (π - 7 * p / 8 + p) = p / 2 + 2 * π + 2 * π by ring, cos_add_two_pi,
      cos_add_two_pi]
  rw [h1, h2]
  have : cos (p / 2) < cos 0 :=
    cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  rw [cos_zero] at this
  linarith

end OMA.P333878

open OMA.P333878 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333878.main) := by
  intro h
  have h0 : (∫ t in (0 : ℝ)..2 * Real.pi,
      Complex.exp (Complex.I * (((fun t : ℝ => 2 * t) t : ℝ) : ℂ))) = 0 := by
    have := integral_all 0
    simpa using this
  obtain ⟨l, hl, hper⟩ := h (fun t => 2 * t) φ0 contDiff_θ.contDiffOn contDiff_φ0.contDiffOn
    h0 integral_all
  obtain ⟨t, ht, htp, hne⟩ := not_periodic l hl
  exact hne (hper t ht htp)
