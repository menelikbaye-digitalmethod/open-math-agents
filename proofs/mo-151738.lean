import OMAStatements.S_mo_151738
import Mathlib

private abbrev Idx := Σ _ : Fin 2, Fin 1
private noncomputable def Mx : Matrix Idx Idx ℂ := fun x y => if y.1 < x.1 then 0 else if x.1 = 1 then -1 else 1
private noncomputable def Px : Matrix Idx Idx ℂ := fun x y => if y.1 < x.1 then 0 else if x.1 = 1 then -1 else if y.1 = 0 then 1 else 1 / 2
private noncomputable def dx : Idx → ℂ := fun x => if x.1 = 0 then 1 else -1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151738.main) := by
  intro h
  have hPP : Px * Px = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; obtain rfl := Subsingleton.elim a b
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Px]
  have hMP : Mx * Px = Px * Matrix.diagonal dx := by
    ext ⟨i, a⟩ ⟨j, b⟩; obtain rfl := Subsingleton.elim a b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Mx, Px, dx, Matrix.diagonal_apply] <;>
      (try norm_num) <;> (try exact Subsingleton.elim _ _)
  have key := h 2 (fun _ => 1) Mx (fun x y hxy => by simp [Mx, hxy])
    (fun i => ⟨2, by decide, by
      ext a b; fin_cases i <;> simp [sq, Matrix.mul_apply, Mx, Matrix.one_apply] <;> exact Subsingleton.elim _ _⟩)
    ⟨Px, dx, IsUnit.of_mul_eq_one Px hPP, by rw [Matrix.inv_eq_left_inv hPP, mul_assoc, hMP, ← mul_assoc, hPP, one_mul]⟩
    ⟨0, 0⟩ ⟨1, 0⟩ (by simp)
  simp [Mx] at key
