import OMAStatements.S_mo_391275
import Mathlib

open OMA.S_mo_391275

theorem OMA.solution : type_of% @OMA.S_mo_391275.main := by
  let f : Sphere → ℂ := fun x => x.val 0
  have hf : f ∈ V2 := by
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro x
    simp [f]
  refine ⟨f, hf, f, hf, ?_⟩
  rintro ⟨A, htr, hA⟩
  let e0 : Sphere := ⟨fun i => if i = 0 then 1 else 0, by simp [ite_pow]⟩
  let e1 : Sphere := ⟨fun i => if i = 1 then 1 else 0, by simp [ite_pow]⟩
  let e2 : Sphere := ⟨fun i => if i = 2 then 1 else 0, by simp [ite_pow]⟩
  have h0 := hA e0
  have h1 := hA e1
  have h2 := hA e2
  simp [e0, e1, e2, f, Pi.mul_apply, Fin.sum_univ_three] at h0 h1 h2 htr
  have : (1 : ℂ) = 0 := by linear_combination h0 + h1 + h2 + htr
  exact one_ne_zero this
