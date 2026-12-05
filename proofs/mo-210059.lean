import OMAStatements.S_mo_210059

open MeasureTheory Set Filter OMA.S_mo_210059
open scoped ENNReal

namespace OMAFoldAux

noncomputable def step (t : ℝ) : ℝ := if t ≤ 1 then 1 else -1

theorem step_mem : MemLp step 2 (intervalMeasure 2) := by
  apply (memLp_const (1 : ℝ)).mono'
  · exact (measurable_const.piecewise measurableSet_Iic measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      unfold step
      split <;> simp

noncomputable def w : IntervalL2 2 := step_mem.toLp step

theorem w_nonzero : w ≠ 0 := by
  intro h
  have hz : step =ᵐ[intervalMeasure 2] (0 : ℝ → ℝ) :=
    step_mem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)
  have hfalse : ∀ᵐ _ ∂intervalMeasure 2, False := hz.mono fun t ht => by
    change step t = 0 at ht
    unfold step at ht
    split at ht <;> norm_num at ht
  have : (ae (intervalMeasure 2)).NeBot :=
    ae_restrict_neBot.mpr (by norm_num [Real.volume_Ioc])
  exact (Filter.Eventually.exists hfalse).elim fun _ hf => hf

noncomputable def v : IntervalL2 2 := ‖w‖⁻¹ • w

theorem v_norm : ‖v‖ = 1 := by
  simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w_nonzero)]

theorem v_ae : ∀ᵐ t ∂intervalMeasure 2, v t = ‖w‖⁻¹ * step t := by
  filter_upwards [Lp.coeFn_smul (‖w‖⁻¹) w, step_mem.coeFn_toLp] with t h₁ h₂
  change w t = step t at h₂
  calc
    v t = ‖w‖⁻¹ * w t := h₁
    _ = ‖w‖⁻¹ * step t := by rw [h₂]

theorem shift_ae {p : ℝ → Prop} (h : ∀ᵐ t ∂intervalMeasure 2, p t) :
    ∀ᵐ t ∂intervalMeasure 1, p (t + 1) := by
  have h' := ae_imp_of_ae_restrict h
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ))
  have h'' : ∀ᵐ t ∂(volume : Measure ℝ), t + 1 ∈ Ioc (0 : ℝ) 2 → p (t + 1) :=
    hp.quasiMeasurePreserving.ae h'
  filter_upwards [ae_restrict_of_ae h'', ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with t ht ht'
  exact ht ⟨by linarith [ht'.1], by linarith [ht'.2]⟩

theorem basis_countable {ι : Type} (b : HilbertBasis ι ℝ (IntervalL2 2)) :
    Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
  · intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.2 hij, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
      norm_num
    rw [dist_eq_norm]
    by_contra! h
    have hn := norm_nonneg (b i - b j)
    nlinarith [mul_nonneg hn (show 0 ≤ 1 - ‖b i - b j‖ by linarith)]
  · exact fun _ => Metric.isOpen_ball
  · exact fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩

end OMAFoldAux

open OMAFoldAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210059.main) := by
  classical
  intro h
  have hv : Orthonormal ℝ (Subtype.val : ({v} : Set (IntervalL2 2)) → IntervalL2 2) := by
    refine ⟨?_, ?_⟩
    · intro i
      have hi : i.val = v := mem_singleton_iff.mp i.property
      simpa only [hi] using v_norm
    · intro i j hij
      exact (hij (Subtype.ext ((mem_singleton_iff.mp i.property).trans
        (mem_singleton_iff.mp j.property).symm))).elim
  obtain ⟨s, b, hs, hb⟩ := hv.exists_hilbertBasis_extension
  let i : s := ⟨v, hs (mem_singleton v)⟩
  have hi : b i = v := congrFun hb i
  have := basis_countable b
  obtain ⟨c, hc⟩ := h s b
  have hc0 : c i = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hv₀ := ae_restrict_of_ae_restrict_of_subset
      (μ := volume) (Ioc_subset_Ioc_right (show (1 : ℝ) ≤ 2 by norm_num)) v_ae
    filter_upwards [hc i, hv₀, shift_ae v_ae, ae_restrict_mem (μ := volume)
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with t ht ht₀ ht₁ hmem
    rw [hi, ht₀, ht₁] at ht
    have hlt : ¬ t + 1 ≤ 1 := by linarith [hmem.1]
    simpa [step, hmem.2, hlt] using ht
  have hnorm := c.orthonormal.norm_eq_one i
  simp [hc0] at hnorm
