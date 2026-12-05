import OMAStatements.S_mo_496331
import Mathlib
open OMA.S_mo_496331
 theorem OMA.solution : type_of% @OMA.S_mo_496331.main := by
  have heq : (fun x : Plane => alpha x (u x)) = J := by
    funext x
    simp [alpha, u, J]
  have hd : ∀ x : Plane, HasFDerivAt (fun y => alpha y (u y)) J x := by
    intro x
    rw [heq]
    exact J.hasFDerivAt
  refine ⟨?_, ?_, hd, ?_, ?_⟩
  · intro p x y
    simp [dot, Prod.sub_def]
    <;> ring
  · rw [heq]
    exact J.contDiff
  · intro v w
    simp [dot, J]
    <;> ring
  · intro x h
    have hz : fderiv ℝ u x = 0 := by
      exact fderiv_const_apply ((0,0),1)
    rw [(hd x).fderiv, hz] at h
    have hh := congrArg Prod.snd h
    norm_num [J, alpha] at hh
