import OMAStatements.S_mo_364814

open Polynomial

private lemma iter_C_mul_deriv (c : Polynomial ℂ) (k : ℕ) (p : Polynomial (Polynomial ℂ)) :
    (fun x : Polynomial (Polynomial ℂ) => C c * derivative x)^[k] p =
      C (c ^ k) * (derivative^[k] p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Polynomial.derivative_C_mul, pow_succ', map_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  refine ⟨p.natDegree + 1, ?_⟩
  rw [iter_C_mul_deriv, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree), mul_zero]
