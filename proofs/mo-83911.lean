import OMAStatements.S_mo_83911
import Mathlib

-- For a 2 by 2 matrix M, adj M = tr(M) I - M, so adj is an involution, adj diag(1,0) = diag(0,1),
-- and (X - M)(X - adj M) = X^2 - tr(M) X + det(M), which is the characteristic polynomial.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_83911
open OMA.S_mo_83911

end OMA.P_mo_83911

open OMA.S_mo_83911 OMA.P_mo_83911 in
theorem OMA.solution : type_of% @OMA.S_mo_83911.main := by
  intro K _ _
  refine ⟨fun M => ?_, ⟨!![1, 0; 0, 0], ?_⟩, fun M => ?_⟩
  · rw [Matrix.adjugate_adjugate _ (by simp)]
    simp
  · rw [Matrix.adjugate_fin_two_of]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · have hsum : M + M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, add_comm]
    have hprod : M * M.adjugate = M.det • (1 : Matrix (Fin 2) (Fin 2) K) := Matrix.mul_adjugate M
    have key : (Polynomial.X - Polynomial.C M) * (Polynomial.X - Polynomial.C M.adjugate) =
        Polynomial.X ^ 2 - Polynomial.C (M + M.adjugate) * Polynomial.X +
          Polynomial.C (M * M.adjugate) := by
      rw [sub_mul, mul_sub, mul_sub, Polynomial.X_mul_C, Polynomial.C_add, Polynomial.C_mul,
        add_mul, pow_two]
      abel
    rw [key, hsum, hprod, Matrix.charpoly_fin_two]
    simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Algebra.algebraMap_eq_smul_one]
