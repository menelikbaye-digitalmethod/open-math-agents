import OMAStatements.S_mo_133807
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix

private noncomputable def crossForm : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun t := !![0, t.1, t.2; t.1, 0, 0; t.2, 0, 0]
  map_add' t u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply]
  map_smul' c t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

private noncomputable def diagForm : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun t := !![t.1, 0; 0, t.2]
  map_add' t u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply]
  map_smul' c t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

private noncomputable def v (C : Matrix (Fin 2) (Fin 3) ℂ)
    (t : ℂ × ℂ) (i : Fin 2) : ℂ :=
  C i 1 * t.1 + C i 2 * t.2

private theorem entry_formula (C : Matrix (Fin 2) (Fin 3) ℂ)
    (t : ℂ × ℂ) (i j : Fin 2) :
    (C * crossForm t * C.transpose) i j =
      C i 0 * v C t j + v C t i * C j 0 := by
  simp [crossForm, v, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133807.main) := by
  intro h
  let S := LinearMap.range crossForm
  let T := LinearMap.range diagForm
  have hs : ∀ M ∈ S, Matrix.IsSymm M := by
    rintro _ ⟨t, rfl⟩
    change (crossForm t).transpose = crossForm t
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ht : ∀ N ∈ T, Matrix.IsSymm N := by
    rintro _ ⟨t, rfl⟩
    change (diagForm t).transpose = diagForm t
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let A : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1]
  let B : Matrix (Fin 3) (Fin 2) ℂ := !![0, 1; 1, 0; 0, 0]
  have hab : ∀ N ∈ T, ∃ M ∈ S, A * M * B = N := by
    rintro _ ⟨t, rfl⟩
    refine ⟨crossForm t, ⟨t, rfl⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, crossForm, diagForm, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨C, hC⟩ := h 3 2 S T hs ht ⟨A, B, hab⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hC (diagForm (1, 0)) ⟨(1, 0), rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hC (diagForm (0, 1)) ⟨(0, 1), rfl⟩
  have hdiag11 : C 1 0 * v C b 1 + v C b 1 * C 1 0 = 1 :=
    (entry_formula C b 1 1).symm.trans (congrArg (fun M => M 1 1) hb)
  have hc : C 1 0 ≠ 0 := by
    intro hz
    simp [hz] at hdiag11
  have ha11 : C 1 0 * v C a 1 + v C a 1 * C 1 0 = 0 :=
    (entry_formula C a 1 1).symm.trans (congrArg (fun M => M 1 1) ha)
  have ha01 : C 0 0 * v C a 1 + v C a 0 * C 1 0 = 0 :=
    (entry_formula C a 0 1).symm.trans (congrArg (fun M => M 0 1) ha)
  have ha00 : C 0 0 * v C a 0 + v C a 0 * C 0 0 = 1 :=
    (entry_formula C a 0 0).symm.trans (congrArg (fun M => M 0 0) ha)
  have hv1 : v C a 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (1 / 2 : ℂ) * ha11)).resolve_left hc
  have hv0 : v C a 0 = 0 := (mul_eq_zero.mp (by simpa [hv1] using ha01)).resolve_right hc
  simp [hv0] at ha00
