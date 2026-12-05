import OMAStatements.S_mo_91720
import Mathlib

open OMA.S_mo_91720

private def u (p : P) : ℝ := 1 - p.1 * p.2.1

private theorem xu : dx u = fun p => -p.1 := by
  funext p
  have h := ((hasDerivAt_const p.2.1 (1:ℝ)).sub ((hasDerivAt_id p.2.1).const_mul p.1)).deriv
  change deriv (fun x => 1 - p.1 * x) p.2.1 = 0 - p.1 * 1 at h
  simpa [dx,u] using h

private theorem yu : dy u = fun _ => 0 := by
  funext p
  simp [dy,u]

private theorem tu : dt u = fun p => -p.2.1 := by
  funext p
  unfold dt u
  convert ((hasDerivAt_const p.1 (1:ℝ)).sub ((hasDerivAt_id p.1).mul_const p.2.1)).deriv using 1 <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91720.main) := by
  intro h
  have xx : dx (dx u) = fun _ => 0 := by rw [xu]; funext p; simp [dx]
  have xy : dx (dy u) = fun _ => 0 := by rw [yu]; funext p; simp [dx]
  have yx : dy (dx u) = fun _ => 0 := by rw [xu]; funext p; simp [dy]
  have yy : dy (dy u) = fun _ => 0 := by rw [yu]; funext p; simp [dy]
  specialize h (fun xy => (-xy.1^2,0)) (fun p => -p.2.1) u (by fun_prop) (by fun_prop) (by unfold u; fun_prop) (by intro t; unfold u; fun_prop)
  specialize h (xx ▸ continuous_const) (xy ▸ continuous_const) (yx ▸ continuous_const) (yy ▸ continuous_const)
  specialize h (by intro t x y hy; simp only [xx, yy]; simp only [tu,xu,yu,u]; nlinarith) (by simp [yu]) (by simp [u]) 1 2 (1/2) (by norm_num) (by constructor <;> norm_num)
  norm_num [u] at h
