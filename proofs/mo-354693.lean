import OMAStatements.S_mo_354693
import Mathlib

open Filter Topology OMA.S_mo_354693

private theorem rootLimit (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (r ^ n * c) ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc' : Tendsto (fun n : ℕ ↦ c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow hi (.inl hc.ne')
  have base : Tendsto (fun n : ℕ ↦ r * c ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by simpa using (tendsto_const_nhds (x := r)).mul hc'
  apply base.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.mul_rpow (pow_nonneg hr _) hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_354693.main := by
  intro H hnorm hinner hcomp T ℓ μ he hnormEigen x hx
  have val (y : H) (hy : ℓ y ≠ 0) : localRadius T y = ‖T‖ := by
    have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ map_zero ℓ)
    have hl : 0 < ‖ℓ‖ := norm_pos_iff.mpr (fun h ↦ hy (by rw [h]; rfl))
    have lo (n : ℕ) : ℓ ((T : H → H)^[n] y) = μ^n * ℓ y := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', he, ih, pow_succ]; ring
    have up (n : ℕ) : ‖(T : H → H)^[n] y‖ ≤ ‖T‖^n * ‖y‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        exact (T.le_opNorm _).trans (by rw [mul_assoc]; gcongr)
    have low (n : ℕ) : ‖T‖^n * (‖ℓ y‖ / ‖ℓ‖) ≤ ‖(T : H → H)^[n] y‖ := by
      rw [← mul_div_assoc, div_le_iff₀ hl, mul_comm _ ‖ℓ‖, ← hnormEigen, ← norm_pow, ← norm_mul, ← lo]
      exact ℓ.le_opNorm _
    apply Filter.Tendsto.limsup_eq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (rootLimit _ _ (norm_nonneg T) (div_pos (norm_pos_iff.mpr hy) hl))
      (rootLimit _ _ (norm_nonneg T) (norm_pos_iff.mpr hy0))
      (fun n ↦ Real.rpow_le_rpow (by positivity) (low n) (by positivity))
      (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (up n) (by positivity))
  refine ⟨val x hx, fun z hz ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, ℓ (z n) ≠ 0 :=
    (ℓ.continuous.continuousAt.tendsto.comp hz).eventually (isOpen_compl_singleton.mem_nhds hx)
  rw [val x hx]
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (val (z n) hn).symm)
