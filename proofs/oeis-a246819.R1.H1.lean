import OMAReductions.R_oeis_a246819_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a246819_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hc
  obtain ⟨N, hN⟩ := h k
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 := hN n hn
  have h2 : ((k : ℝ) + 1) * |((OMA.S_oeis_a246819.a n : ℤ) : ℝ)|
      ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hP : (0 : ℝ) ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP]
  have hA : (0 : ℝ) ≤ |((OMA.S_oeis_a246819.a n : ℤ) : ℝ)| := abs_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 < c * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_right hk'.le hA]
