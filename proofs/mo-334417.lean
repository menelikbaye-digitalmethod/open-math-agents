import OMAStatements.S_mo_334417
import Mathlib

open Filter Set Polynomial OMA.S_mo_334417

-- With one edge and γ = 1/4, the determinant is the edge weight itself.
private theorem oneEdgeDet (x : ℝ) :
    entropyDet (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (1 / 4) (fun _ => x) = x := by
  rw [entropyDet, Matrix.det_fin_two]
  norm_num [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.diagonal_apply, incidence, Fin.isValue]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334417.main) := by
  intro h
  obtain ⟨P, hP⟩ := h 2 1 (fun _ => 0) (fun _ => 1) (by decide)
    (fun _ _ _ => Subsingleton.elim _ _) (1 / 4) (by norm_num)
  let Q : ℝ[X] := MvPolynomial.eval₂ C (fun _ => X) P
  have hEval (x : ℝ) (hx : 0 < x) : (-Q).eval x = Real.log x := by
    have hw := hP (fun _ => x) (fun _ => hx) (by simpa only [oneEdgeDet] using hx)
    rw [oneEdgeDet] at hw
    have hQ : Q.eval x = MvPolynomial.eval (fun _ => x) P := by
      have hC : (evalRingHom x).comp C = RingHom.id ℝ := by ext c; simp
      change Q.eval x = MvPolynomial.eval₂ (RingHom.id ℝ) (fun _ => x) P
      simp only [Q, MvPolynomial.polynomial_eval_eval₂, hC, eval_X]
    simp [hQ, hw]
  have heq : EqOn (fun x => (-Q).eval x) Real.log (Ioi (0 : ℝ)) := hEval
  have hLog : Tendsto Real.log (nhdsWithin 0 (Ioi 0)) (nhds ((-Q).eval 0)) :=
    ((-Q).continuousWithinAt : ContinuousWithinAt (fun x => (-Q).eval x) (Ioi 0) 0).tendsto.congr'
      heq.eventuallyEq_nhdsWithin
  exact not_tendsto_atBot_of_tendsto_nhds hLog Real.tendsto_log_nhdsGT_zero
