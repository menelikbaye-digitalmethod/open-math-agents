import OMAStatements.S_mo_249971
import Mathlib

open OMA.S_mo_249971

private def v : Form 1 := fun x i => if i = 0 then 1 else x 0
private def s : Form 1 := fun _ i => if i = 0 then 0 else 1

private lemma derivCoord (x : Space 1) : fderiv ℝ (fun y : Space 1 => y 0) x = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1+1) => ℝ) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1+1) => ℝ) 0).hasFDerivAt.fderiv

private lemma factor (x : Space 1) (i j : Fin (1+1)) : exterior v x i j = v x i * s x j - v x j * s x i := by
  fin_cases i <;> fin_cases j <;> norm_num [exterior, v, s, derivCoord, basisVec]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249971.main) := by
  intro H
  have h := H 1 Set.univ v isOpen_univ (by
    intro i
    fin_cases i <;> simp [v] <;> fun_prop) (by simp [v]) (by
    intro x hx
    refine ⟨Set.univ, s, isOpen_univ, Set.mem_univ _, Set.Subset.rfl, ?_, fun y _ => factor y⟩
    intro i
    exact contDiffOn_const) (0 : Space 1) (Set.mem_univ _) 0 1
  have hv : normalized v = v := by funext x i; simp [normalized, v]
  rw [hv, factor] at h
  norm_num [v, s] at h
