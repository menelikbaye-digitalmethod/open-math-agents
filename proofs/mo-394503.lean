import OMAStatements.S_mo_394503

/-!
Take `p = x^2 + y^2` (the example given by Jonny Evans in a comment on the question). Its real
zeros are exactly the points with `x = y = 0`, and its partial derivatives `2x`, `2y`, `0` all
vanish there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394503.main := by
  let p : MvPolynomial (Fin 3) ℝ := .X 0 ^ 2 + .X 1 ^ 2
  have zeros (x : Fin 3 → ℝ) : MvPolynomial.eval x p = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
    simpa [p, sq] using (mul_self_add_mul_self_eq_zero (a := x 0) (b := x 1))
  refine ⟨p, ?_, Set.ext fun x => zeros x, ?_⟩
  · intro h
    have := (zeros (fun _ => 1)).mp (by simp [h])
    norm_num at this
  · intro x hx i
    obtain ⟨h0, h1⟩ := (zeros x).mp hx
    simp [p, Derivation.leibniz_pow, MvPolynomial.pderiv_X, h0, h1]
