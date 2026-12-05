import OMAStatements.S_mo_427152
import Mathlib

open OMA.S_mo_427152

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427152.main) := by
  intro h
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  have hc (c : ℝ) : CircleSmooth L (fun _ => c) := ⟨contDiff_const, fun _ => rfl⟩
  have he := h L hL (fun _ => 0) (fun _ => -1) (fun _ => 1) (hc _) (hc _) (hc _) (fun _ => by norm_num)
  obtain ⟨v, ⟨hv, hp⟩, hvEq⟩ := he.mp ⟨fun _ => -1, hc _, by intro x; simp⟩
  have hshift : (fun x => v (x + L)) = v := funext hp
  have hdper : Function.Periodic (deriv v) L := by
    intro x
    rw [← deriv_comp_add_const, hshift]
  have hdiff := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hv).2).1
  have hi := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := L) (deriv v) (funext hvEq) (fun x _ => hdiff x) continuous_const.continuousOn
  rw [hdper.eq, sub_self] at hi
  simp at hi
  linarith
