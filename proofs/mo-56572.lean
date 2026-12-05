import OMAStatements.S_mo_56572
import Mathlib

namespace OMA.X56572
open OMA.S_mo_56572

noncomputable def uu : BlockData 3 2 := fun i j k =>
  if k = 0 then (if i = j then 1 else 0) else (if i = 1 ∧ j = 0 then 2 else 0)
noncomputable def vv : BlockData 3 2 := fun i j k =>
  if k = 0 ∧ i = j then 1 else 0
def f0 : Frame := ![![1,0,0],![0,1,0],![0,0,1]]
def g0 : Frame := ![![0,1,0],![0,0,1],![1,0,0]]

end OMA.X56572

open OMA.S_mo_56572 OMA.X56572 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56572.main) := by
  intro h
  have key := h 3 2 (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 0) uu vv
    ⟨g0, ![0,1], by
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [g0, dotProduct, Fin.sum_univ_three],
      by simp [IsUnitVector, dotProduct, Fin.sum_univ_two],
      by simp [cost, blockResidual, g0, uu, vv, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two]⟩
    f0 ![1,0]
    (by intro i j; fin_cases i <;> fin_cases j <;>
        simp [f0, dotProduct, Fin.sum_univ_three])
    (by simp [IsUnitVector, dotProduct, Fin.sum_univ_two])
    (by
      intro g hg
      have h0 := hg 0 0
      have h1 := hg 1 1
      simp [dotProduct, Fin.sum_univ_three] at h0 h1
      simp [cost, blockResidual, f0, uu, vv, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two]
      nlinarith)
    (by
      intro η hη
      simp [IsUnitVector, dotProduct, Fin.sum_univ_two] at hη
      simp [cost, blockResidual, f0, uu, vv, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two]
      nlinarith)
  simp [cost, blockResidual, f0, uu, vv, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two] at key
