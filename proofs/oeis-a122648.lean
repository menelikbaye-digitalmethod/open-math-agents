import OMAStatements.S_oeis_a122648

open PowerSeries OMA.S_oeis_a122648

private theorem E_derivative : derivative ℚ E = 2*X*E := by
  rw [E, derivative_subst (HasSubst.X_pow (by decide : 2 ≠ 0)),
    derivative_exp, derivative_pow]
  simp only [derivative_X, mul_one, Nat.cast_ofNat]
  ring

private theorem H_derivative : derivative ℚ H = 2*H := by
  have hx : HasSubst (C (2:ℚ)*X) := HasSubst.X'.mul_right
  rw [H, derivative_subst hx, derivative_exp]
  have hC : C (2:ℚ) = (2:PowerSeries ℚ) := map_natCast C 2
  simp only [Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  rw [hC]
  ring

private theorem egf_derivative : derivative ℚ egf =
    C (1/2:ℚ) * (2*X*E*(H+1)+E*(2*H)) := by
  simp only [egf, Derivation.leibniz, derivative_C, smul_eq_mul,
    add_zero, map_add, E_derivative, H_derivative,
    Derivation.map_one_eq_zero]
  ring

private theorem egf_ode : derivative ℚ (derivative ℚ egf) -
    (4*X+2)*derivative ℚ egf + (4*X^2+4*X-2)*egf = 0 := by
  have hd2 : derivative ℚ (2:PowerSeries ℚ) = 0 :=
    (derivative ℚ).map_natCast 2
  rw [egf_derivative]
  simp only [Derivation.leibniz, derivative_C, smul_eq_mul,
    derivative_X, map_add, E_derivative, H_derivative,
    Derivation.map_one_eq_zero, hd2, add_zero, mul_one]
  simp only [egf]
  ring

private theorem ode_coeff (k : ℕ) :
    ((k:ℚ)+4)*((k:ℚ)+3)*coeff (k+4) egf -
      2*((k:ℚ)+3)*coeff (k+3) egf - (4*(k:ℚ)+10)*coeff (k+2) egf +
      4*coeff (k+1) egf + 4*coeff k egf = 0 := by
  have hC2 : C (2:ℚ) = (2:PowerSeries ℚ) := map_natCast C 2
  have hC4 : C (4:ℚ) = (4:PowerSeries ℚ) := map_natCast C 4
  have hh : derivative ℚ (derivative ℚ egf) - C 2*derivative ℚ egf -
      C 4*(X^1*derivative ℚ egf) - C 2*egf + C 4*(X^1*egf) + C 4*(X^2*egf) = 0 := by
    rw [hC2, hC4]
    linear_combination egf_ode
  have hc := congrArg (coeff (k+2)) hh
  simp only [map_add, map_sub, map_zero, coeff_C_mul, coeff_X_pow_mul',
    show 1 ≤ k+2 by omega, show 2 ≤ k+2 by omega, if_true,
    coeff_derivative] at hc
  push_cast at hc
  linear_combination hc

private theorem step (k : ℕ) :
    a (k+4)-2*a (k+3)+2*(-2*(k:ℚ)-5)*a (k+2)+
      4*((k:ℚ)+2)*a (k+1)+4*((k:ℚ)+2)*((k:ℚ)+1)*a k = 0 := by
  have hc := congrArg (fun q : ℚ => (Nat.factorial (k+2) : ℚ)*q) (ode_coeff k)
  simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_zero] at hc ⊢
  linear_combination hc

theorem OMA.solution : type_of% @OMA.S_oeis_a122648.main := by
  intro n hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k+4 := by omega
  rw [heq, show k+4-1=k+3 by omega, show k+4-2=k+2 by omega,
    show k+4-3=k+1 by omega, show k+4-4=k by omega]
  convert step k using 1
  push_cast
  ring
