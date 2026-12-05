import OMAStatements.S_oeis_a088538

/-!
In Aktar's iteration both the imaginary part and the argument halve at
each step. Writing θₙ = (π/4) 2⁻ⁿ, the real part is 2⁻ⁿ cos θₙ / sin θₙ.
-/
open Real Filter Topology OMA.S_oeis_a088538

noncomputable def y (n : ℕ) : ℝ := (1 / 2 : ℝ)^n
noncomputable def Z1 (n : ℕ) : ℝ := (π / 4) * y n
lemma Z2 (n : ℕ) : 0 < y n := by unfold y; positivity
lemma Z3 (n : ℕ) : y (n + 1) = y n / 2 := by simp [y, pow_succ, div_eq_mul_inv]
lemma Z4 (n : ℕ) : Z1 n = 2 * Z1 (n + 1) := by
  unfold Z1
  rw [Z3]
  ring
lemma Z5 (n : ℕ) : 0 < Z1 n := by
  exact mul_pos (by positivity) (Z2 n)
lemma Z6 (n : ℕ) : Z1 n ≤ π / 4 := by
  have hy : y n ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ π / 4)).trans_eq (mul_one _)
lemma Z7 (n : ℕ) : 0 < sin (Z1 n) :=
  Real.sin_pos_of_pos_of_lt_pi (Z5 n) (by linarith [Z6 n, pi_pos])
lemma Z8 (z : ℂ) (t b : ℝ) (hs : 0 < sin t) (hb : 0 < b)
    (hr : z.re = b * cos t / sin t) (hi : z.im = b) : ‖z‖ = b / sin t := by
  have hsq : ‖z‖^2 = (b / sin t)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg z, div_pos hb hs]
lemma Z9 (n : ℕ) :
    (u n).re = y n * cos (Z1 n) / sin (Z1 n) ∧ (u n).im = y n := by
  induction n with
  | zero =>
    norm_num [u, y, Z1, Real.cos_pi_div_four, Real.sin_pi_div_four]
  | succ n ih =>
    obtain ⟨hr,hi⟩ := ih
    have hnorm := Z8 (u n) (Z1 n) (y n) (Z7 n) (Z2 n) hr hi
    constructor
    · rw [u, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, hr, hnorm, Z3]
      rw [Z4 n, Real.cos_two_mul, Real.sin_two_mul]
      have hs := Z7 (n + 1)
      have hc : 0 < cos (Z1 (n + 1)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Z5 (n + 1), pi_pos],
          by linarith [Z6 (n + 1), pi_pos]⟩
      field_simp
      ring
    · simp [u, Complex.div_ofNat_im, hi, Z3]
open Real Filter Topology OMA.S_oeis_a088538 

theorem OMA.solution : type_of% @OMA.S_oeis_a088538.main := by
  have ht : Tendsto Z1 atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (π / 4) * (1 / 2 : ℝ)^n) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul (π / 4)
  have hc : Tendsto (fun n => cos (Z1 n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using Real.continuous_cos.continuousAt.tendsto.comp ht
  have hs : Tendsto (fun n => sinc (Z1 n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using Real.continuous_sinc.continuousAt.tendsto.comp ht
  have hlim := (hc.div hs (by norm_num)).const_mul (4 / π)
  simp only [div_one, mul_one] at hlim
  apply hlim.congr
  intro n
  change 4 / π * (cos (Z1 n) / sinc (Z1 n)) = _
  rw [(Z9 n).1, sinc_of_ne_zero (Z5 n).ne']
  field_simp [pi_ne_zero, (Z7 n).ne', (Z5 n).ne']
  unfold Z1
  ring
