import OMAStatements.S_mo_491126
import Mathlib
open OMA.S_mo_491126 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_491126.main := by
  let a := Real.pi / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a < Real.pi / 2 := by dsimp [a]; linarith [Real.pi_pos]
  have trig (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi/2) : 0 < Real.sin t ∧ 0 < Real.cos t :=
    ⟨Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos]), Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩⟩
  obtain ⟨hs, hc⟩ := trig a ha hb
  have hp : 0 < prob a := by unfold prob; positivity
  have hq : prob a < 1 := by unfold prob; nlinarith [Real.sin_sq_add_cos_sq a, mul_self_pos.mpr hc.ne']
  have hspeed (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi/2) : speed t = 2 := by
    obtain ⟨hs', hc'⟩ := trig t ht ht'
    have hd : HasDerivAt prob (2 * Real.sin t * Real.cos t) t := by
      change HasDerivAt (Real.sin ^ 2) _ t
      simpa using (Real.hasDerivAt_sin t).pow 2
    have he : HasDerivAt (fun s => 1 - prob s) (0 - 2 * Real.sin t * Real.cos t) t := by
      exact (hasDerivAt_const t (1 : ℝ)).sub hd
    unfold speed
    rw [hd.deriv, he.deriv, prob, show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
    have eqn : (2 * Real.sin t * Real.cos t)^2 / Real.sin t^2 + (0 - 2 * Real.sin t * Real.cos t)^2 / Real.cos t^2 = 4 := by
      calc
        _ = 4 * Real.cos t^2 + 4 * Real.sin t^2 := by field_simp [hs'.ne', hc'.ne']; ring
        _ = 4 := by linarith [Real.sin_sq_add_cos_sq t]
    rw [eqn]; norm_num
  refine ⟨a, ha, hb, hp, hq, fun t ht => hspeed t ht.1 (ht.2.trans hb), ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    have hi : IntervalIntegrable (fun _ => (2 : ℝ)) volume 0 a := intervalIntegrable_const
    exact hi.1.congr_fun (fun t ht => (hspeed t ht.1 (lt_of_le_of_lt ht.2 hb)).symm) measurableSet_Ioc
  · simp [kl, prob, show 0 < Real.sin a ^ 2 by exact hp]
