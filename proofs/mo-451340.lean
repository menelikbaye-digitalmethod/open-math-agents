import OMAStatements.S_mo_451340

-- g = n-th forward difference of x^(n+1); g(x) - (n+1)! x is 1-periodic, so g is linear on ℤ.
theorem OMA.solution : type_of% @OMA.S_mo_451340.main := fun
  | n + 1, _ => by
    let g := (fwdDiff 1)^[n] fun x : ℤ => x ^ (n + 1)
    have h : Function.Periodic (fun x => g x - (n + 1).factorial * x) 1 := fun x => by
      have := congrFun (fwdDiff_iter_eq_factorial (R := ℤ) (n := n + 1)) x
      simp [Function.iterate_succ_apply', fwdDiff] at this
      linarith
    refine ⟨n + 1, fun j => (-1) ^ (n - j.1) * n.choose j, (↑), (n + 1).factorial, g 0, by positivity, Polynomial.funext fun x => ?_⟩
    have := h.int_mul_eq x
    simp [Polynomial.eval_finsetSum, Finset.sum_range, fwdDiff_iter_eq_sum_shift, g] at this ⊢
    linarith
