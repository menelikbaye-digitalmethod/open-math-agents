import OMAStatements.S_mo_323880
import Mathlib

open OMA.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hu01 hp hq hf
  have hu0 : (fun t => u t 0) = fun _ => (0 : ℝ) := funext fun t => (hu01 t).1
  have hu1 : (fun t => u t 1) = fun _ => (0 : ℝ) := funext fun t => (hu01 t).2
  have hp' : u 0 = p := funext hp
  have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) :=
    funext fun x => deriv_const x (0 : ℝ)
  have hq0 : q 0 = 0 := by rw [← hq 0, hu0, deriv_const]
  have hq1 : q 1 = 0 := by rw [← hq 1, hu1, deriv_const]
  have hf0 : f 0 = -E * deriv (deriv p) 0 := by
    rw [← hf 0, hu0, hd0, deriv_const, hp']
    ring
  have hf1 : f 1 = -E * deriv (deriv p) 1 := by
    rw [← hf 1, hu1, hd0, deriv_const, hp']
    ring
  exact ⟨hq0, hq1, hf0, hf1⟩
