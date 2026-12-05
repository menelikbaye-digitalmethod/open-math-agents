import OMAStatements.S_mo_270726

open OMA.S_mo_270726 MeasureTheory Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_270726.main := by
  classical
  intro p hp _ f hfinite hf
  have congrRep {u v : ℝ → EReal} (h : u =ᵐ[volume] v) :
      representative u = representative v := by
    have hm : ballMean u = ballMean v := by
      funext x r
      exact average_congr (ae_restrict_of_ae (h.fun_comp EReal.toReal))
    funext x
    simp only [representative, hm]
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average volume (hf.locallyIntegrable hp) 0
  have ha : representative f =ᵐ[volume] f := by
    filter_upwards [hdiff, hfinite] with x hx hfin
    have h : Tendsto (ballMean f x) (𝓝[>] 0) (𝓝 (f x).toReal) :=
      hx (fun _ : ℝ => x) id tendsto_id (by simp)
    rw [representative, if_pos ⟨_, h⟩, h.limUnder_eq, EReal.coe_toReal hfin.1 hfin.2]
  refine ⟨representative f, ⟨ha, fun x => congrFun (congrRep ha).symm x⟩, ?_⟩
  rintro g ⟨hg, hfixed⟩
  exact (funext hfixed).trans (congrRep hg)
