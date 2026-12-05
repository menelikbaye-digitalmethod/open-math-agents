import OMAStatements.S_mo_237722
import Mathlib
open OMA.S_mo_237722 Filter Topology
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237722.main) := by
  intro h
  let a : Fin 1 → Fin 1 → ℤ := fun _ _ => 1
  let v : Fin 1 → ℂ := fun _ => 1
  have E (g : Fin 1 → ℂˣ) (i : Fin 1) : act a g v i = (g 0 : ℂ) := by simp [act, a, v]
  have hc := h 1 1 (by decide) (by decide) a v (by
    refine ⟨fun _ => 1, ?_⟩
    simpa [Function.comp_def, E, ray, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_exp_atTop)
  have hz : (0 : Fin 1 → ℂ) ∈ Set.range (fun g => act a g v) := by
    apply hc.mem_of_tendsto (f := fun t : ℝ => act a (ray (fun _ => -1) t) v) (b := atTop)
    · apply tendsto_pi_nhds.mpr
      intro i
      simpa [Function.comp_def, E, ray] using (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero)
    · exact Eventually.of_forall fun t => ⟨_, rfl⟩
  obtain ⟨g,hg⟩ := hz
  exact (g 0).ne_zero (by simpa [E] using congrFun hg 0)
