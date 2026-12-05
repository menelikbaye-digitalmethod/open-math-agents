import OMAReductions.R_Erdos714_erdos_714_R2

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R2.H1 := by
  intro h r hr
  obtain ⟨C, N, hC, hN⟩ := h r hr
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  set e : ℕ := extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) with he
  have hcast : (n : ℝ) ^ (2 * r - 1) ≤ (C : ℝ) ^ r * (e : ℝ) ^ r := by
    exact_mod_cast hN n hn
  set a : ℝ := (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) with hadef
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrr : (r : ℝ) ≠ 0 := by
    have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    exact this.ne'
  have har : a ^ r = (n : ℝ) ^ (2 * r - 1) := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    field_simp
  have hle : a ≤ (C : ℝ) * (e : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity)
    rw [mul_pow, har]
    exact hcast
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCr]
  linarith
