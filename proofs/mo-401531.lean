import OMAStatements.S_mo_401531
import Mathlib

open OMA.S_mo_401531

theorem OMA.solution : type_of% @OMA.S_mo_401531.main := by
  rintro ⟨F, n, hF, h⟩
  have hz : curvature Initial (n 0) = 0 := by
    let L : (Fin 2 → ℝ) →L[ℝ] Event := ContinuousLinearMap.pi
      (fun i => (![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] : Fin 3 → ((Fin 2 → ℝ) →L[ℝ] ℝ)) i)
    have hL : (L : (Fin 2 → ℝ) → Event) = Initial := by
      funext p i
      fin_cases i <;> rfl
    have hd : fderiv ℝ Initial = fun _ => L := by
      rw [← hL]
      funext p
      exact L.fderiv
    simp [curvature, hd, fderiv_const, Lorentz]
  have hh := h 1 one_pos
  rw [hF, hz] at hh
  exact (not_lt_of_ge bot_le) hh
