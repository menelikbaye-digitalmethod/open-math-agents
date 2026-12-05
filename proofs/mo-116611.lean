import OMAStatements.S_mo_116611

open Set Filter MeasureTheory OMA.S_mo_116611
open scoped Topology

private lemma loss_on_period (s : ℝ → ℝ) :
    loss Int.fract (fun _ => 1) s =
      ∫ x in Ioo (0 : ℝ) 1, (s x - x)^2 + (deriv s x - 1)^2 := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1.le, by simpa using hx.2⟩
  simp [Int.fract, hf]

private lemma loss_nonneg (s : ℝ → ℝ) : 0 ≤ loss Int.fract (fun _ => 1) s :=
  integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma zero_loss (s : ℝ → ℝ) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, s x = x) :
    loss Int.fract (fun _ => 1) s = 0 := by
  rw [loss_on_period]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have he : s =ᶠ[𝓝 x] id := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hs y hy
      have hder : deriv s x = 1 := he.deriv_eq.trans (deriv_id x)
      simp [hs x hx, hder]
    _ = 0 := by simp

private lemma minimizing (s : ℝ → ℝ) (hs : ContDiff ℝ 1 s) (hz : ∀ x ∈ Ioo (0 : ℝ) 1, s x = x) :
    IsMinimizer Int.fract (fun _ => 1) s := by
  refine ⟨hs, fun u _ => ?_⟩
  rw [zero_loss s hz]
  exact loss_nonneg u

private lemma not_periodic_minimizer (u : ℝ → ℝ)
    (hu : IsMinimizer Int.fract (fun _ => 1) u) : ¬ Function.Periodic u 1 := by
  intro hp
  have hzero : loss Int.fract (fun _ => 1) u = 0 := by
    apply le_antisymm _ (loss_nonneg u)
    simpa only [zero_loss id (fun _ _ => rfl)] using hu.2 id contDiff_id
  let error : ℝ → ℝ := fun x => (u x - x)^2 + (deriv u x - 1)^2
  have hc : Continuous error :=
    ((hu.1.continuous.sub continuous_id).pow 2).add
      ((hu.1.continuous_deriv_one.sub continuous_const).pow 2)
  have hi : Integrable error (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hz : (∫ x in Ioo (0 : ℝ) 1, error x) = 0 := by
    rw [← loss_on_period]
    exact hzero
  have hae : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hi).mp hz] with x hx
    have hs : (u x - x)^2 + (deriv u x - 1)^2 = 0 := hx
    change u x = x
    nlinarith [sq_nonneg (deriv u x - 1)]
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have he := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1)
    hae hu.1.continuous.continuousOn continuous_id.continuousOn
  have h0 : u 0 = 0 := he (by simp)
  have h1 : u 1 = 1 := he (by simp)
  have hperiod : u 1 = u 0 := by simpa using hp 0
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_116611.main := by
  let t : ℝ → ℝ := fun x => x + Real.smoothTransition (x - 1)
  have ht : ContDiff ℝ 1 t :=
    contDiff_id.add (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hne : (id : ℝ → ℝ) ≠ t := by
    intro h
    have he := congrFun h 2
    norm_num [t, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)] at he
  have hdata : MemLp (Int.fract : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound measurable_fract.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
        exact (Int.fract_lt_one x).le)
  refine ⟨Int.fract, fun _ => 1, Int.fract_add_one, fun _ => rfl, hdata,
    memLp_const 1, id, t, hne,
    minimizing _ contDiff_id (fun _ _ => rfl), minimizing _ ht ?_, ?_, not_periodic_minimizer⟩
  · intro x hx
    simp [t, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2.le)]
  · intro T hT hp
    have he := hp 0
    simp at he
    exact hT.ne' he
