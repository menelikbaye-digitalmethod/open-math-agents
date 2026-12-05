import OMAStatements.S_oeis_a157240

namespace OMA.S_oeis_a157240

open scoped Quaternion TensorProduct

private def qi : Hamilton := ⟨0,1,0,0⟩
private def qj : Hamilton := ⟨0,0,1,0⟩

/-- A rational square-zero witness. -/
noncomputable def witness : Floretion :=
  (1/4 : ℝ) • (qi ⊗ₜ[ℝ] (1 : Hamilton) + qj ⊗ₜ[ℝ] qj)

private theorem pure_coord (r s : Fin 4) (x y : Hamilton) :
    coordinate r s (x ⊗ₜ[ℝ] y) =
    ![x.re,x.imI,x.imJ,x.imK] r * ![y.re,y.imI,y.imJ,y.imK] s := by
  change (quaternionBasis.tensorProduct quaternionBasis).repr (x ⊗ₜ[ℝ] y) (r,s) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  change ![y.re,y.imI,y.imJ,y.imK] s * ![x.re,x.imI,x.imJ,x.imK] r = _
  exact mul_comm _ _


private theorem pure_tes (x y : Hamilton) : tes (x ⊗ₜ[ℝ] y)=x.re*y.re :=
  pure_coord 0 0 x y

theorem witness_sq : witness^2=0 := by
  have ii : qi*qi= -1 := by
    ext <;> norm_num [qi,QuaternionAlgebra.mk_mul_mk]
  have jj : qj*qj= -1 := by
    ext <;> norm_num [qj,QuaternionAlgebra.mk_mul_mk]
  have ij : qi*qj= -(qj*qi) := by
    ext <;> norm_num [qi,qj,QuaternionAlgebra.mk_mul_mk]
  rw [witness,pow_two,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,ii,jj,ij,one_mul,mul_one,
    TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]
  module

/-- The stronger integrality condition holds in all sixteen coordinates. -/
theorem witness_coordinates (n : ℕ) (r s : Fin 4) :
    ∃ z : ℤ, 4*coordinate r s (witness^n)=(z : ℝ) := by
  cases n with
  | zero =>
    refine ⟨if r=0 ∧ s=0 then 4 else 0,?_⟩
    rw [pow_zero,Algebra.TensorProduct.one_def,pure_coord]
    fin_cases r <;> fin_cases s <;> norm_num
  | succ n =>
    cases n with
    | zero =>
      refine ⟨if (r=1 ∧ s=0) ∨ (r=2 ∧ s=2) then 1 else 0,?_⟩
      rw [pow_one,witness,map_smul,map_add,pure_coord,pure_coord]
      simp only [smul_eq_mul]
      fin_cases r <;> fin_cases s <;> norm_num [qi,qj] <;> decide
    | succ n =>
      refine ⟨0,?_⟩
      rw [show n+1+1=n+2 by omega,pow_add,witness_sq]
      simp

theorem reversed_sum_square : 4*tes ((witness+sigma witness)^2)=1/2 := by
  simp only [witness,sigma,map_smul,map_add,TensorProduct.comm_tmul,pow_two,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,Algebra.TensorProduct.tmul_mul_tmul,pure_tes,smul_eq_mul]
  norm_num [qi,qj,QuaternionAlgebra.re_mul,QuaternionAlgebra.mk_mul_mk]

end OMA.S_oeis_a157240

open OMA.S_oeis_a157240 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157240.main) := by
  intro h
  have bad := h witness (fun n => witness_coordinates n 0 0) 2
  obtain ⟨z,hz⟩ := bad
  rw [reversed_sum_square] at hz
  have zl : (0:ℝ)<(z:ℝ) := by linarith
  have zu : (z:ℝ)<1 := by linarith
  have pos : (0:ℤ)<z := by exact_mod_cast zl
  have lt : z<(1:ℤ) := by exact_mod_cast zu
  omega

