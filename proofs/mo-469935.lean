import OMAStatements.S_mo_469935
import Mathlib
open OMA.S_mo_469935 MeasureTheory Set
private theorem density_const (k : ℕ) (c : ℝ) (x : E) : density k (fun _ => c) x = c ^ 2 := by
  induction k generalizing c x with
  | zero => rfl
  | succ k ih =>
    have hz (i j : Fin 3) : rot i j (fun _ => c) = fun _ => 0 := by
      funext y
      simp [rot]
    simp [density, hz, ih]
private theorem angular_const (k : ℕ) (c : ℝ) : angularSq k (fun _ => c) = 4 * Real.pi * c ^ 2 := by
  simp [angularSq, density_const, intervalIntegral.integral_const]
  ring
private theorem radial_zero (c r : ℝ) : radial (fun _ => c) 0 r = fun _ => c := by
  funext x
  simp [radial]
private theorem wz (τ : ℝ) (k : ℕ) : weightedSq τ k (radial (fun _ => 0) 0) = fun _ => 0 := by
  funext r
  simp [weightedSq, radial_zero, angular_const]
private theorem const_not_mem {δ : ℝ} (hδ : δ < 0) (k : ℕ) : ¬ weightedMem δ k (radial (fun _ => 1) 0) := by
  intro h
  unfold weightedMem at h
  have h' := h.mono_set (Ioi_subset_Ici_self : Ioi (1 : ℝ) ⊆ Ici 1)
  have he : weightedSq δ k (radial (fun _ => 1) 0) = fun r => (4 * Real.pi) * r ^ (-2 * δ - 1) := by
    funext r
    simp [weightedSq, radial_zero, angular_const, mul_comm]
  rw [he] at h'
  have h'' := Integrable.const_mul h' (4 * Real.pi)⁻¹
  have hp : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hi : IntegrableOn (fun r : ℝ => r ^ (-2 * δ - 1)) (Ioi 1) := by
    unfold IntegrableOn at *
    simpa [← mul_assoc, inv_mul_cancel₀ hp] using h''
  have := (integrableOn_Ioi_rpow_iff (t := 1) (by norm_num)).mp hi
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_469935.main := by
  intro k hk δ hδ
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, contDiff_const, ?_, by simp, ?_, const_not_mem hδ.2 k, ?_⟩
  · intros; simp [lap]
  · rw [weightedMem, wz]; exact integrableOn_zero
  · intro C hC
    have hd : 0 < -δ := neg_pos.mpr hδ.2
    let r := (C + 1) ^ (-δ)⁻¹
    have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by positivity)
    have he : r ^ (-δ) = C + 1 := Real.rpow_inv_rpow (by linarith) hd.ne'
    refine ⟨r, hr, ?_⟩
    have h1 : radial (fun _ => 1) 1 r = fun _ => 0 := by funext x; simp [radial, iteratedDeriv_one]
    have hp : 0 < Real.sqrt 4 * Real.sqrt Real.pi := by positivity
    simpa [weightedNorm, wz, radial_zero, angular_const, h1, he] using
      (mul_lt_mul_of_pos_right (lt_add_one C) hp)
