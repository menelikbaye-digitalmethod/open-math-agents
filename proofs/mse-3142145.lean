import OMAStatements.S_mse_3142145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3142145.main := by
  refine ⟨Real.deriv_exp, ?_⟩
  rintro ⟨p, hp⟩
  have hfun : (fun x : ℝ => p.eval x) = Real.exp := funext hp
  have hd : Polynomial.derivative p = p := by
    apply Polynomial.funext
    intro x
    have h1 : deriv (fun x : ℝ => p.eval x) x = (Polynomial.derivative p).eval x :=
      Polynomial.deriv p
    rw [← h1, hfun, Real.deriv_exp, hp x]
  have hp0 : p = 0 := by
    by_contra hne
    by_cases hdeg : p.natDegree = 0
    · have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [hc, Polynomial.derivative_C] at hd
      exact hne (hc.trans hd.symm)
    · have hlt := Polynomial.natDegree_derivative_lt hdeg
      rw [hd] at hlt
      exact lt_irrefl _ hlt
  have h0 := hp 0
  rw [hp0, Polynomial.eval_zero, Real.exp_zero] at h0
  exact zero_ne_one h0
