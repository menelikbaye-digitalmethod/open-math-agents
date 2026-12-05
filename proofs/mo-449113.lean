import OMAStatements.S_mo_449113
import Mathlib
open MeasureTheory Set Filter Topology Real OMA.S_mo_449113
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449113.main) := by
  intro H
  let η := fun s : ℝ => exp s * (1 - exp s)
  let f := fun p : ℝ × ℝ × ℝ × ℝ => exp p.2.2.1 * sin ((exp p.2.2.1)⁻¹ ^ 2 * p.1)
  have he : IntegrableOn exp (Iic (0:ℝ)) := integrableOn_exp_Iic 0
  have ha : AnalyticOnNhd ℝ f univ := by
    intro p hp
    have h₁ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ => q.1) p :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).analyticAt p
    have h₂ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) p :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).analyticAt p
    have hex : AnalyticAt ℝ exp p.2.2.1 := by fun_prop
    have h₃ := AnalyticAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) (g := exp) (x := p) hex h₂
    exact h₃.mul (analyticAt_sin.comp (x := p) (((h₃.inv (exp_ne_zero _)).pow 2).mul h₁))
  have hη : Tendsto η atBot (𝓝 0) := by
    simpa [η] using tendsto_exp_atBot.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_exp_atBot)
  have hi (e : ℝ) : IntegrableOn (integrand f (fun _ => 0) η 0 e) (Iic 0) := by
    apply he.mono'
    · apply Continuous.aestronglyMeasurable
      change Continuous (fun s : ℝ => exp s * sin ((exp s)⁻¹ ^ 2 * (0 + e * η s)))
      unfold η
      fun_prop (disch := exact fun x => exp_ne_zero x)
    · apply Filter.Eventually.of_forall
      intro s
      simp only [integrand, f, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos s)]
      exact mul_le_of_le_one_right (exp_nonneg _) (abs_sin_le_one _)
  have h := (H f (fun _ _ _ => 0) (fun _ => 0) η 0 ha (by fun_prop) (by unfold η; fun_prop) (by simp [η]) hη (by simp [f]) hi).1
  have hd (s : ℝ) : deriv (fun e => integrand f (fun _ => 0) η 0 e s) 0 = 1 - exp s := by
    simp only [integrand, f, zero_add]
    have hd' := ((((hasDerivAt_id (0:ℝ)).mul_const (η s)).const_mul ((exp s)⁻¹ ^ 2)).sin.const_mul (exp s)).deriv
    simp only [id_eq, mul_zero, zero_mul, cos_zero, one_mul] at hd'
    rw [hd']
    dsimp [η]
    field_simp
  simp_rw [hd] at h
  have eq : (fun s : ℝ ↦ 1 - exp s) + exp = (fun _ ↦ 1) := by ext s; simp
  have hh := h.add he
  rw [eq] at hh
  simpa [IntegrableOn, integrable_const_iff, isFiniteMeasure_restrict, Real.volume_Iic] using hh
