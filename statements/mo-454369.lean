import Mathlib

/-!
# Ratio of theta functions as roots of polynomials, the entry Q_1

Source: https://mathoverflow.net/questions/454369
Credit: @zarnab222-dev

The question tabulates irreducible polynomials P_n, Q_n, R_n with
Q_n(theta_4(0,q_n)/theta_2(0,q_n)) = 0, where q_n = exp(-pi sqrt n), and lists Q_1(x) = x - 1.
This states the entry n = 1 of the Q column of that table: with
theta_2(q) = sum over integers n of q^((n+1/2)^2) and theta_4(q) = sum over integers n of
(-1)^n q^(n^2), as in the source, the ratio theta_4(q_1)/theta_2(q_1) is a root of x - 1.
Powers of the real number q with real exponents are real powers; the sums are over all integers.
-/

namespace OMA.S_mo_454369

/-- The theta function theta_2 at z = 0, as a function of the real nome q. -/
noncomputable def theta2 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2)

/-- The theta function theta_4 at z = 0, as a function of the real nome q. -/
noncomputable def theta4 (q : ℝ) : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * q ^ ((n : ℝ) ^ 2)

theorem main :
    theta4 (Real.exp (-Real.pi * Real.sqrt 1)) / theta2 (Real.exp (-Real.pi * Real.sqrt 1)) - 1 = 0 := by
  sorry

end OMA.S_mo_454369
