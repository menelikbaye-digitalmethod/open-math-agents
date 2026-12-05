import OMAStatements.S_mo_54589
import Mathlib

open OMA.S_mo_54589
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54589.main) := fun claim => by
  let c : ℝ := √2 / 2
  have hc : c^2 = 1/2 := by norm_num [c, div_pow]
  have hne : c ≠ 0 := by norm_num [c]
  obtain ⟨a, b, d, hd⟩ := (claim 1 2 (by decide) (by decide) (fun _ _ => c) (fun _ t => (2*t^2-1)^2)
    (fun i t => if i = 0 then 4*t^2*(1-t^2) else 0) (linearIndependent_unique_iff.2 fun h => hne (congrFun h 0))
    (fun _ => by simp [Fin.sum_univ_two, hc] <;> norm_num) (fun _ => ⟨0, 1, by decide, hne, hne⟩) fun x hx => by
      simp [Fin.sum_univ_two] at hx ⊢
      rw [show 2*(c*x 0+c*x 1)^2-1 = 2*x 0*x 1 by linear_combination 2*(x 0+x 1)^2*hc + hx]
      linear_combination 4 * (x 0)^2 * hx).1 0
  have := hd 0 (by norm_num)
  have := hd 1 (by norm_num)
  have := hd (-1) (by norm_num)
  have := hd (1/2) (by norm_num)
  norm_num at *
  linarith
