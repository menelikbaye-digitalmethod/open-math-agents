import OMAStatements.S_mo_282596

open Polynomial OMA.S_mo_282596

theorem OMA.solution : type_of% @OMA.S_mo_282596.main := by
  have gaussianDeriv (x : ℝ) : HasDerivAt gaussian ((-2 * x) * gaussian x) x := by
    unfold gaussian
    convert (((hasDerivAt_id' x).pow 2).neg).exp using 1 <;>
      first | rfl | (simp; ring)
  intro n
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP, hDegree, hDeriv⟩ := ih
    let Q : ℝ[X] := C (-2) * X * P
    have hC : (C (-2) : ℝ[X]) ≠ 0 := by simp
    have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
    have hQ : Q.natDegree = n + 1 := by
      dsimp [Q]
      rw [natDegree_mul (mul_ne_zero hC hX) hP, natDegree_mul hC hX,
        natDegree_C, natDegree_X, hDegree]
      omega
    have hSmall : P.derivative.natDegree < Q.natDegree := by
      have h := natDegree_derivative_le P
      omega
    have hNext : (P.derivative + Q).natDegree = n + 1 :=
      (natDegree_add_eq_right_of_natDegree_lt hSmall).trans hQ
    refine ⟨P.derivative + Q, ne_zero_of_natDegree_gt (n := 0) (by omega), hNext, ?_⟩
    intro x
    rw [iteratedDeriv_succ,
      show iteratedDeriv n gaussian = (fun y => P.eval y * gaussian y) from funext hDeriv]
    change deriv ((fun y : ℝ => P.eval y) * gaussian) x = _
    rw [((P.hasDerivAt x).mul (gaussianDeriv x)).deriv]
    simp [Q]
    ring
