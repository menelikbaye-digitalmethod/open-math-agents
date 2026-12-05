import OMAStatements.S_mo_392878
import Mathlib

namespace OMA.W253

open OMA.S_mo_392878

abbrev V6 := Fin 6 → ℚ

abbrev HQ := Quaternion ℚ

theorem no_pair (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] Module.End ℚ V6)
  let a : Module.End ℚ V6 := e A
  let b : Module.End ℚ V6 := e B
  have haa : a * a = -1 := by
    simp only [a, ← map_mul, hA, map_neg, map_one]
  have hbb : b * b = -1 := by
    simp only [b, ← map_mul, hB, map_neg, map_one]
  have hba : b * a = -(a * b) := by
    have : a * b + b * a = 0 := by
      simp only [a, b, ← map_mul, ← map_add, hAB, map_zero]
    exact eq_neg_of_add_eq_zero_right this
  let q : QuaternionAlgebra.Basis (Module.End ℚ V6) (-1 : ℚ) 0 (-1) :=
    { i := a, j := b, k := a * b
      i_mul_i := by rw [haa]; simp
      j_mul_j := by rw [hbb]; simp
      i_mul_j := rfl
      j_mul_i := by rw [hba]; simp }
  let f : HQ →ₐ[ℚ] Module.End ℚ V6 := q.liftHom
  let _ : Module HQ V6 := Module.compHom V6 f.toRingHom
  have : IsScalarTower ℚ HQ V6 := by
    constructor
    intro r x v
    show f (r • x) v = r • f x v
    rw [map_smul]
    rfl
  have h := Module.finrank_mul_finrank ℚ HQ V6
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h
  omega

def J : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0]

theorem J_t : J.transpose * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  constructor
  · refine ⟨fun _ => OMA.W253.J, fun _ => OMA.W253.J_t, fun _ => OMA.W253.J_sq, ?_⟩
    intro i j h
    exact absurd (Subsingleton.elim i j) h
  · rintro m ⟨A, -, hsq, hanti⟩
    by_contra hm
    rw [not_le] at hm
    exact OMA.W253.no_pair (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (hsq _) (hsq _)
      (hanti _ _ (by simp [Fin.ext_iff]))
