import OMAStatements.S_mo_103457
import Mathlib

open OMA.S_mo_103457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103457.main) := by
  intro h
  have key := h 0 (fun t => by simp)
  have h0 : (⇑(0 : SchwartzMap ℝ ℝ)) = fun _ : ℝ => (0 : ℝ) := by
    funext t; simp
  rw [h0] at key
  have hf : ∀ m, fhat m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro m; funext ξ; simp [fhat, radial]
  have hh : ∀ m ξ i j, hessian m (fun _ : ℝ => (0 : ℝ)) ξ i j = 0 := by
    intro m ξ i j
    simp only [hessian, hf]
    rw [iteratedFDeriv_fun_zero]
    simp
  have hcm : CompletelyMonotone (fun _ : ℝ => (0 : ℝ)) := by
    intro k t _
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_zero]
    simp
  have hW := key.mpr hcm 1 one_pos (EuclideanSpace.single 0 1) (by simp)
  simp only [hh, sub_zero] at hW
  obtain ⟨_, h2⟩ := hW
  have := h2 (x := Finsupp.single 0 1) (by simp)
  simp at this
