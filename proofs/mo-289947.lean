import OMAStatements.S_mo_289947

namespace OMA.X_mo_289947

open MeasureTheory ProbabilityTheory Set Filter Topology OMA.S_mo_289947
open scoped NNReal ENNReal

private lemma bandwidthVar_zero : bandwidthVar 0 = 0 := by
  apply Subtype.ext
  exact zero_pow (by decide : 2 ≠ 0)

private instance finiteMix {n : ℕ} (a : Sample n) (α : ℝ) : IsFiniteMeasure (mix a α) := by
  constructor
  simp [mix,Measure.smul_apply,Measure.finsetSum_apply,ENNReal.smul_def]
  finiteness

private lemma quadrature {n : ℕ} (a : Sample n) (α : ℝ) (f : ℝ → ℝ)
    (hf : ∀ i, Integrable f (gaussianReal (a i) (bandwidthVar α))) :
    (∫ y, f y ∂(mix a α)) = quad a α f := by
  rw [mix,integral_smul_nnreal_measure,integral_finsetSum_measure (fun i _ => hf i)]
  by_cases h : α = 0
  · subst α
    simp [quad,avg,bandwidthVar_zero,NNReal.smul_def]
  · have hv : bandwidthVar α ≠ 0 := by
      intro he
      exact h (sq_eq_zero_iff.mp (congrArg Subtype.val he))
    simp [quad,h,avg,integral_gaussianReal_eq_integral_smul hv,NNReal.smul_def]

private lemma empirical {n : ℕ} (a : Sample n) (u : ℝ → ℝ) :
    (∫ x, u x ∂(mix a 0)) = avg (fun i => u (a i)) := by
  rw [quadrature,quad,if_pos rfl]
  intro i
  simp [bandwidthVar_zero,integrable_dirac]

private lemma emp_integrable {n : ℕ} (a : Sample n) (u : ℝ → ℝ) :
    Integrable u (mix a 0) := by
  change Integrable u (((((n+1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) • _)
  apply Integrable.smul_measure _ ENNReal.coe_ne_top
  apply integrable_finsetSum_measure.mpr
  intro i _
  simp [bandwidthVar_zero,integrable_dirac]

private lemma env_integrable {n : ℕ} (a w : Sample n) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (envelope p a w M) ν := by
  classical
  have hcont : Continuous (envelope p a w M) := by
    unfold envelope
    refine continuous_const.min (Continuous.finset_inf'_apply Finset.univ_nonempty ?_)
    intro i _
    exact (((continuous_const.sub continuous_id).abs.rpow_const (fun _ => Or.inr (by linarith))).sub
      continuous_const)
  apply Integrable.of_bound hcont.aestronglyMeasurable (M + ∑ i, |w i|)
  filter_upwards with y
  have hL : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hlo : -(∑ i, |w i|) ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => |a i-y|^p-w i) := by
    apply Finset.le_inf'
    intro i _
    have hi : |w i| ≤ ∑ j, |w j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    linarith [le_abs_self (w i),Real.rpow_nonneg (abs_nonneg (a i-y)) p]
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩

private lemma clip_tendsto {ν : Measure ℝ} [IsFiniteMeasure ν] {v : ℝ → ℝ}
    (hv : Integrable v ν) :
    Tendsto (fun n : ℕ => ∫ y, min (v y) (n:ℝ) ∂ν) atTop (𝓝 (∫ y, v y ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => |v y|)
  · intro n
    exact hv.aestronglyMeasurable.inf aestronglyMeasurable_const
  · exact hv.abs
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _)), (min_le_left _ _).trans (le_abs_self _)⟩
  · filter_upwards with y
    apply tendsto_const_nhds.congr'
    obtain ⟨k,hk⟩ := exists_nat_ge (v y)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (min_eq_left (hk.trans (by exact_mod_cast hn))).symm

private lemma reform {n : ℕ} (a : Sample n) {p : ℝ} (hp : 1 ≤ p) (α : ℝ) :
    transport p (mix a 0) (mix a α) = numerical p a α := by
  classical
  unfold transport numerical
  congr 1
  ext t
  constructor
  · rintro ⟨u,v,_,hv,hc,ht⟩
    let w : Sample n := fun i => u (a i)
    rw [empirical] at ht
    have hlim := (clip_tendsto hv).const_add (avg w)
    obtain ⟨k,hk⟩ := (hlim.eventually (eventually_gt_nhds ht)).exists
    refine ⟨w,(k:ℝ),by positivity,fun i j h => congrArg u h,?_⟩
    have henv := env_integrable a w hp (show 0 ≤ (k:ℝ) by positivity)
    rw [← quadrature a α _ (fun i => henv _)]
    apply lt_of_lt_of_le hk
    apply add_le_add_right
    apply integral_mono (hv.inf (integrable_const _)) (henv _)
    intro y
    apply le_min (min_le_right _ _)
    apply Finset.le_inf'
    intro i _
    exact (min_le_left _ _).trans (by have := hc (a i) y; dsimp [w]; linarith)
  · rintro ⟨w,M,hM,hw,ht⟩
    let u (x : ℝ) := if hx : x ∈ Set.range a then w hx.choose else -M
    have hu (i) : u (a i) = w i := by
      have h : a i ∈ Set.range a := ⟨i,rfl⟩
      simp only [u,dif_pos h]
      exact hw _ _ h.choose_spec
    have henv := env_integrable a w hp hM
    refine ⟨u,envelope p a w M,emp_integrable a u,henv _,?_,?_⟩
    · intro x y
      by_cases h : x ∈ Set.range a
      · obtain ⟨i,rfl⟩ := h
        rw [hu]
        have hh := (min_le_right M _).trans
          (Finset.inf'_le (fun j => |a j-y|^p-w j) (Finset.mem_univ i))
        dsimp [envelope]
        linarith
      · simp only [u,dif_neg h]
        exact (by have hh : envelope p a w M y ≤ M := min_le_left _ _
                  linarith [Real.rpow_nonneg (abs_nonneg (x-y)) p])
    · simpa only [empirical,hu,quadrature a α _ (fun _ => henv _)] using ht

end OMA.X_mo_289947

open MeasureTheory Set OMA.S_mo_289947 OMA.X_mo_289947 in
theorem OMA.solution : type_of% @OMA.S_mo_289947.main := by
  intro n a p x h penalty hp _ _
  refine ⟨fun α _ => reform a hp α,?_⟩
  apply iSup_congr
  intro α
  rw [reform a hp α.val,quadrature]
  intro i
  exact (integrable_const _).indicator measurableSet_Icc

