import OMAStatements.S_mo_52762
import Mathlib

open Filter Topology

namespace OMA.P_mo_52762

noncomputable def ff (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![-(y 2 * y 1), y 2 * y 0, -(y 2) ^ 3]

noncomputable def VV (y : Fin 3 → ℝ) : ℝ := y 0 * y 0 + y 1 * y 1 + y 2 * y 2

noncomputable def th (t : ℝ) : ℝ := Real.sqrt (2 * t + 1)

noncomputable def xx (t : ℝ) : Fin 3 → ℝ := ![Real.cos (th t), Real.sin (th t), (th t)⁻¹]

lemma ff_contDiff : ContDiff ℝ 1 ff := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [ff] <;> fun_prop

lemma VV_contDiff : ContDiff ℝ 1 VV := by
  unfold VV
  fun_prop

lemma VV_fderiv (y v : Fin 3 → ℝ) :
    fderiv ℝ VV y v = 2 * y 0 * v 0 + 2 * y 1 * v 1 + 2 * y 2 * v 2 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) y
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) y
  have h := ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  have h' : HasFDerivAt VV _ y := h
  rw [h'.fderiv]
  simp
  ring

lemma VV_dot (y : Fin 3 → ℝ) : fderiv ℝ VV y (ff y) = -2 * (y 2) ^ 4 := by
  rw [VV_fderiv]
  simp [ff]
  ring

lemma ff_zero_iff (y : Fin 3 → ℝ) (h : y 2 = 0) : ff y = 0 := by
  funext i
  fin_cases i <;> simp [ff, h]

lemma VV_tendsto : Tendsto VV (cocompact (Fin 3 → ℝ)) atTop := by
  have hn := tendsto_norm_cocompact_atTop (E := Fin 3 → ℝ)
  have hle : ∀ y : Fin 3 → ℝ, ‖y‖ ≤ VV y + 1 := by
    intro y
    have hV : 0 ≤ VV y + 1 := by unfold VV; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    refine (pi_norm_le_iff_of_nonneg hV).2 ?_
    intro i
    rw [Real.norm_eq_abs]
    have key : ∀ a : ℝ, |a| ≤ a * a + 1 := by
      intro a
      rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]
    fin_cases i <;> simp <;> unfold VV
    · nlinarith [key (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    · nlinarith [key (y 1), sq_nonneg (y 0), sq_nonneg (y 2)]
    · nlinarith [key (y 2), sq_nonneg (y 1), sq_nonneg (y 0)]
  have h2 : Tendsto (fun y => VV y + 1) (cocompact (Fin 3 → ℝ)) atTop :=
    tendsto_atTop_mono hle hn
  have h3 := tendsto_atTop_add_const_right _ (-1) h2
  simpa using h3

lemma th_pos (t : ℝ) (ht : 0 ≤ t) : 0 < th t := by
  unfold th
  apply Real.sqrt_pos.2
  linarith

lemma th_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt th (th t)⁻¹ t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 := h1.sqrt (by linarith)
  have hp := th_pos t ht
  unfold th at hp ⊢
  convert h2 using 1
  field_simp

lemma xx_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt xx (ff (xx t)) t := by
  have hp := th_pos t ht
  have hd := th_deriv t ht
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp [xx, ff]
    have := hd.cos
    exact this.congr_deriv (by ring)
  · simp [xx, ff]
    have := hd.sin
    exact this.congr_deriv (by ring)
  · simp [xx, ff]
    have := hd.inv hp.ne'
    exact this.congr_deriv (by field_simp)

lemma not_conv (p : Fin 3 → ℝ) (h : Tendsto xx atTop (𝓝 p)) : False := by
  have h0 : Tendsto (fun t => xx t 0) atTop (𝓝 (p 0)) := tendsto_pi_nhds.1 h 0
  have hpi := Real.pi_pos
  -- sequences
  have hseq : ∀ c : ℝ, 0 ≤ c → ∀ g : ℕ → ℝ, (∀ k, g k = (((k : ℝ) * (2 * Real.pi) + c) ^ 2 - 1) / 2) →
      Tendsto g atTop atTop := by
    intro c hc g hg
    have hk : Tendsto (fun k : ℕ => (k : ℝ) + (-1 / 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun k => ?_) hk
    rw [hg k]
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg hk0 hc, sq_nonneg c, mul_le_mul_of_nonneg_left h4 hk0,
      mul_nonneg (mul_nonneg hk0 hk0) (by nlinarith [Real.pi_gt_three] : (0:ℝ) ≤ 4 * Real.pi ^ 2 - 1),
      Real.pi_gt_three]
  have hval : ∀ c : ℝ, 0 ≤ c → ∀ k : ℕ,
      xx ((((k : ℝ) * (2 * Real.pi) + c) ^ 2 - 1) / 2) 0 = Real.cos ((k : ℝ) * (2 * Real.pi) + c) := by
    intro c hc k
    simp only [xx, th]
    simp only [Matrix.cons_val_zero]
    congr 1
    have : 2 * ((((k : ℝ) * (2 * Real.pi) + c) ^ 2 - 1) / 2) + 1 = ((k : ℝ) * (2 * Real.pi) + c) ^ 2 := by
      ring
    rw [this, Real.sqrt_sq]
    positivity
  have hA := hseq 0 le_rfl _ (fun k => rfl)
  have hB := hseq Real.pi hpi.le _ (fun k => rfl)
  have hA' := h0.comp hA
  have hB' := h0.comp hB
  have eA : (fun t => xx t 0) ∘ (fun k : ℕ => (((k : ℝ) * (2 * Real.pi) + 0) ^ 2 - 1) / 2) =
      fun _ => (1 : ℝ) := by
    funext k
    simp only [Function.comp]
    rw [hval 0 le_rfl k, add_zero, Real.cos_nat_mul_two_pi]
  have eB : (fun t => xx t 0) ∘ (fun k : ℕ => (((k : ℝ) * (2 * Real.pi) + Real.pi) ^ 2 - 1) / 2) =
      fun _ => (-1 : ℝ) := by
    funext k
    simp only [Function.comp]
    rw [hval Real.pi hpi.le k, Real.cos_nat_mul_two_pi_add_pi]
  rw [eA] at hA'
  rw [eB] at hB'
  have u1 := tendsto_nhds_unique tendsto_const_nhds hA'
  have u2 := tendsto_nhds_unique tendsto_const_nhds hB'
  linarith

end OMA.P_mo_52762

open OMA.P_mo_52762 in
theorem OMA.solution : type_of% @OMA.S_mo_52762.main := by
  refine ⟨3, ff, VV, xx, ff_contDiff, ?_, VV_contDiff, ?_, ?_, VV_tendsto, ?_, ?_⟩
  · refine ⟨0, ![1, 0, 0], ?_, ff_zero_iff _ (by simp), ff_zero_iff _ (by simp)⟩
    intro h
    have := congrFun h 0
    simp at this
  · intro y
    rw [VV_dot]
    nlinarith [sq_nonneg ((y 2) ^ 2)]
  · intro y hy
    rw [VV_dot] at hy
    apply ff_zero_iff
    have : (y 2) ^ 4 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  · intro t ht
    exact (xx_deriv t ht).hasDerivWithinAt
  · rintro ⟨p, _, hp⟩
    exact not_conv p hp
