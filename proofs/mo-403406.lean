import OMAStatements.S_mo_403406
import Mathlib

open OMA.S_mo_403406 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403406.main := by
  intro 𝕜 E _ _ _ _ _ _ _ hE A hs hits ε hε
  let C := closedConvexHull ℝ (thick A ε)
  have hc : Convex ℝ C := convex_closedConvexHull ..
  have ht : ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := fun _ => hE (Submodule.topEquiv (R := 𝕜) (M := E)).finiteDimensional
  have hz : (0 : E) ∈ C := Classical.byContradiction fun h0 => by
    obtain ⟨f, u, hu, hC⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜) hc (isClosed_closedConvexHull ..) h0
    obtain ⟨x, hx, hfx : f x = 0⟩ := hits f.ker f.isClosed_ker fun _ => by
      let : FiniteDimensional 𝕜 (E ⧸ f.ker) := f.toLinearMap.quotKerEquivRange.symm.finiteDimensional
      exact hE (Module.Finite.of_submodule_quotient f.ker)
    have hh := hC x (subset_closedConvexHull (𝕜 := ℝ) (s := thick A ε) ⟨hs x hx, x, hx, by simpa using hε⟩)
    simp [hfx] at hh; exact absurd (hu.trans hh) (by simp)
  obtain ⟨a, ha, -⟩ := hits ⊤ isClosed_univ ht
  let p : E := (2⁻¹ : ℝ) • a
  have hp : ‖p‖ = 2⁻¹ := by simp [p, norm_smul, hs a ha]
  have hp0 : ‖p‖ ≠ 0 := by rw [hp]; norm_num
  have hcnt : ContinuousAt (fun x : E => dist (‖x‖⁻¹ • x) a) p := by fun_prop (disch := assumption)
  refine ⟨⊤, isClosed_univ, ht, ⟨⟨p, Submodule.mem_top⟩, preimage_interior_subset_interior_preimage continuous_subtype_val ?_⟩⟩
  change p ∈ interior C
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hcnt.eventually_lt continuousAt_const (by simpa [hp, p, smul_smul] using hε),
    continuousAt_const.eventually_lt continuous_norm.continuousAt (show (0 : ℝ) < ‖p‖ by rw [hp]; norm_num),
    continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖p‖ < 1 by rw [hp]; norm_num)] with x hx h0x hx1
  simpa [smul_smul, h0x.ne'] using hc.smul_mem_of_zero_mem hz
    (subset_closedConvexHull (𝕜 := ℝ) (s := thick A ε) ⟨by simp [norm_smul, inv_mul_cancel₀ h0x.ne'], a, ha, hx⟩) ⟨h0x.le, hx1.le⟩
