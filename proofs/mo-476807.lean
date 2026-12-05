import OMAStatements.S_mo_476807
import Mathlib
open OMA.S_mo_476807
open scoped Pointwise Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476807.main) := by
  intro h
  let w : Matrix.SpecialLinearGroup (Fin 3) ℂ := ⟨!![0,1,0;0,0,1;1,0,0], by simp [Matrix.det_fin_three]⟩
  let I : Set (Fin (3-1)) := {0}
  let J : Set (Fin (3-1)) := {1}
  have hall : I ∪ J = Set.univ := by ext x; fin_cases x <;> simp [I,J]
  have hw : w ∈ opp I * par J := by rw [h ℂ 3 (by decide) I J hall]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := hw
  have b1 := hb 0 (by decide) 1 0 (by decide) (by decide)
  have b2 := hb 0 (by decide) 2 0 (by decide) (by decide)
  have a0 := ha 1 (by decide) 0 2 (by decide) (by decide)
  have a1 := ha 1 (by decide) 1 2 (by decide) (by decide)
  have entry (i : Fin 3) := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) ℂ => g.1 i 0) hab
  have e (i : Fin 3) : a.1 i 0 * b.1 0 0 = w.1 i 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, b1, b2] using entry i
  have e2 : a.1 2 0 * b.1 0 0 = 1 := e 2
  have bn : b.1 0 0 ≠ 0 := by intro hz; simp [hz] at e2
  have z0 : a.1 0 0 = 0 := (mul_eq_zero.mp (show a.1 0 0 * b.1 0 0 = 0 from e 0)).resolve_right bn
  have z1 : a.1 1 0 = 0 := (mul_eq_zero.mp (show a.1 1 0 * b.1 0 0 = 0 from e 1)).resolve_right bn
  have hd : a.1.det = 1 := a.property
  rw [Matrix.det_fin_three] at hd
  simp [z0,z1,a0,a1] at hd
