import OMAStatements.S_mo_430088

open MeasureTheory Set

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_430088.main := by
  intro d n ρ F G τ w _ _ hF hG hGi hτ hw hsum hmix
  have he : F =ᵐ[ρ] fun x => ∑ i, w i • G (τ i x) := hmix
  have hsm (i) : Integrable (fun x => w i • G (τ i x)) ρ := ((hτ i).integrable_comp_of_integrable hGi).smul (w i)
  have hFi : Integrable F ρ := (integrable_finsetSum _ fun i _ => hsm i).congr he.symm
  refine ⟨hFi, fun h hh hhG => ?_⟩
  have hIG : Integrable (fun x => h (G x)) ρ := (integrable_map_measure hhG.aestronglyMeasurable hG.aemeasurable).1 hhG
  have hIi (i) : Integrable (fun x => h (G (τ i x))) ρ := (hτ i).integrable_comp_of_integrable hIG
  have hJ : (fun x => h (F x)) ≤ᵐ[ρ] fun x => ∑ i, w i * h (G (τ i x)) := by
    filter_upwards [hmix] with x hx
    rw [hx]; exact hh.map_sum_le (fun i _ => hw i) hsum fun _ _ => mem_univ _
  have hc : Continuous h := continuousOn_univ.1 (by simpa using hh.continuousOn_interior)
  obtain ⟨ℓ, c, hl, -⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ (0 : EuclideanSpace ℝ (Fin d)))
    (show h 0 - 1 < h 0 by linarith) isClosed_univ (hc.lowerSemicontinuous.lowerSemicontinuousOn univ) hh
  have hL (x) : ℓ x + c ≤ h x := by simpa [RCLike.re_to_real] using hl ⟨x, mem_univ x⟩
  have hIS : Integrable (fun x => ∑ i, w i * h (G (τ i x))) ρ := integrable_finsetSum _ fun i _ => (hIi i).const_mul _
  have hIF := integrable_of_le_of_le (hc.measurable.comp hF).aestronglyMeasurable
    (ae_of_all _ fun x => hL (F x)) hJ ((ℓ.integrable_comp hFi).add (integrable_const c)) hIS
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable hF.aemeasurable).2 hIF, ?_⟩
  rw [integral_map hF.aemeasurable hc.aestronglyMeasurable, integral_map hG.aemeasurable hhG.aestronglyMeasurable]
  refine (integral_mono_ae hIF hIS hJ).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => (hIi i).const_mul _]
  have hEq (i) : (∫ x, h (G (τ i x)) ∂ρ) = ∫ x, h (G x) ∂ρ := by
    have hm : AEStronglyMeasurable (fun x => h (G x)) (ρ.map (τ i)) := by
      rw [(hτ i).map_eq]; exact hIG.aestronglyMeasurable
    rw [← integral_map (hτ i).measurable.aemeasurable hm, (hτ i).map_eq]
  simp_rw [integral_const_mul, hEq, ← Finset.sum_mul, hsum, one_mul]
