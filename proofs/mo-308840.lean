import OMAStatements.S_mo_308840

-- Problem: Which subspaces of $\ell_p^n$ are isometric?
-- Upstream: formal-conjectures statements/mo-308840.lean:0 (declaration OMA.S_mo_308840.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol_mo_308840

open OMA.S_mo_308840

/-- Evaluating the norm polynomial of `L` at `c` gives the `p`-th power norm of `L c`. -/
theorem eval_normPolynomial {n r : ℕ} (p : ℕ) (hp : Even p)
    (L : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (c : Fin r → ℝ) :
    MvPolynomial.eval c (normPolynomial p L) = normPower p (L c) := by
  unfold normPolynomial normPower
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, Matrix.toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec, hp.pow_abs]

end OMA.Sol_mo_308840

open OMA.S_mo_308840 OMA.Sol_mo_308840 in
theorem OMA.solution : type_of% @OMA.S_mo_308840.main := by
  intro n r s p X Y bX bY _ hp
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨bX.equivFun.symm.trans (U.trans bY.equivFun), ?_⟩
    apply MvPolynomial.funext
    intro c
    rw [eval_normPolynomial p hp, eval_normPolynomial p hp]
    have e : bY.equivFun.symm (bY.equivFun (U (bX.equivFun.symm c))) = U (bX.equivFun.symm c) :=
      bY.equivFun.symm_apply_apply _
    change normPower p (bX.equivFun.symm c : X).val =
      normPower p (bY.equivFun.symm (bY.equivFun (U (bX.equivFun.symm c)))).val
    rw [e]
    exact hU _
  · rintro ⟨S, hS⟩
    refine ⟨bX.equivFun.trans (S.trans bY.equivFun.symm), fun x => ?_⟩
    have h := congrArg (MvPolynomial.eval (bX.equivFun x)) hS
    rw [eval_normPolynomial p hp, eval_normPolynomial p hp] at h
    simpa using h
