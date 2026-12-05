import OMAStatements.S_mo_355376

open OMA.S_mo_355376
open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro estimate
  have hessian_zero : hessianMatrix (n := 1) 0 = 0 := by
    ext i j
    rfl
  have bound := estimate 1 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1
    one_ne_zero (fun x _ => hasFDerivWithinAt_const 0 x _)
    (fun x _ => hasFDerivWithinAt_const 0 x _)
    (fun _ _ => by simpa [hessian_zero] using (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)))
    0 (Set.mem_univ _)
  norm_num [hessian_zero] at bound
