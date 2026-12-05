import OMAStatements.S_mo_460043
import Mathlib
open OMA.S_mo_460043 Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_460043.main := by
  constructor
  · intro r p U V a b hr hp hU hV
    have hUp : ⟪U,p⟫_ℝ = 0 := by rw [real_inner_comm, hU]
    have hpp : ⟪p,p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
    simp [g, polar, dp, norm_smul, Real.norm_eq_abs, hp, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpp, hU, hV, hUp]
    field_simp [show r ≠ 0 by linarith]; ring
  · intro e he
    refine ⟨fun _ => e, fun _ => contDiff_const, fun _ h => ?_, ?_, ?_⟩
    · simp [h] at he
    · intro y hy
      have h0 : y ≠ 0 := by rintro rfl; norm_num at hy
      have hd : DifferentiableAt ℝ (fun t : ℝ => ‖y + t • e‖) 0 := by
        apply DifferentiableAt.norm ℝ
        · fun_prop
        · simpa using h0
      let f := fun t : ℝ => (4 * ‖y + t • e‖)⁻¹
      have hf : DifferentiableAt ℝ f 0 := by
        apply DifferentiableAt.inv
        · exact hd.const_mul 4
        · simp [h0]
      refine ⟨deriv f 0 * (4 * ‖y‖), fun u v => ?_⟩
      have H := hf.hasDerivAt.const_mul ⟪u,v⟫_ℝ
      have eqn : deriv f 0 * (4 * ‖y‖) * g y u v = ⟪u,v⟫_ℝ * deriv f 0 := by unfold g; field_simp [h0]
      rw [eqn]
      simpa [g, f, div_eq_mul_inv] using H
    · have hp (p : Metric.sphere (0 : E) 1) : ‖p.val‖ = 1 := by simpa using p.property
      haveI : Nonempty (Metric.sphere (0 : E) 1) := ⟨⟨e, by simpa using he⟩⟩
      have H := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<4) (tendsto_pow_atTop (by decide : 2 ≠ 0))))
      simpa [g, polar, norm_smul, hp, real_inner_self_eq_norm_sq, he, Real.norm_eq_abs, Function.comp_def] using H
