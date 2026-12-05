import OMAStatements.S_mo_369263
import Mathlib

open OMA.S_mo_369263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369263.main) := by
  classical
  intro h
  let e := AlgHom.id ℝ ℂ
  let c := Complex.conjAe.toAlgHom
  have hc : c ≠ e := by
    intro he
    have hh := DFunLike.congr_fun he Complex.I
    change starRingEnd ℂ Complex.I = Complex.I at hh
    rw [Complex.conj_I] at hh
    have hi := congrArg Complex.im hh
    norm_num at hi
  obtain ⟨z, hz⟩ := h ℝ ℂ ℂ (fun s => if s = e then 1 else 0)
  have h₁ := congrFun hz e
  have h₀ := congrFun hz c
  simp [baseChange, hc] at h₁ h₀
  omega
