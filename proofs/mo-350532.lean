import OMAStatements.S_mo_350532
import Mathlib

/-!
Disproof for mo-350532. Over the rationals take the 2 x 2 matrix with rows (exp, -1) and (0, 0).
The vector (1, exp) is in the kernel. A polynomial vector (a, b) in the kernel has a * exp = b,
and this forces a = 0 (so b = 0): by induction on the degree of a, the derivative gives
a' * exp = b' - b, so a' = 0, a is a constant c, and c * exp is a polynomial only for c = 0.
-/

namespace OMA.P350532

open Polynomial PowerSeries

theorem const_case (c : ℚ) (q : ℚ[X]) (h : ((Polynomial.C c : ℚ[X]) : ℚ⟦X⟧) * exp ℚ = q) :
    c = 0 := by
  have h1 := congrArg (PowerSeries.coeff (q.natDegree + 1)) h
  rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, coeff_exp,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h1
  have h2 : (algebraMap ℚ ℚ) (1 / ((q.natDegree + 1).factorial : ℚ)) ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  exact (mul_eq_zero.mp h1).resolve_right h2

theorem key : ∀ (d : ℕ) (p q : ℚ[X]), p.natDegree ≤ d → (p : ℚ⟦X⟧) * exp ℚ = q → p = 0 := by
  intro d
  induction d with
  | zero =>
    intro p q hd h
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at h ⊢
    rw [const_case _ q h, map_zero]
  | succ d ih =>
    intro p q hd h
    have h1 := congrArg (d⁄dX ℚ) h
    rw [Derivation.leibniz, derivative_exp, derivative_coe, derivative_coe, smul_eq_mul,
      smul_eq_mul, h] at h1
    have h2 : ((Polynomial.derivative p : ℚ[X]) : ℚ⟦X⟧) * exp ℚ
        = ((Polynomial.derivative q - q : ℚ[X]) : ℚ⟦X⟧) := by
      rw [Polynomial.coe_sub, ← h1]; ring
    have h3 : Polynomial.derivative p = 0 :=
      ih _ _ ((Polynomial.natDegree_derivative_le p).trans (by omega)) h2
    have h4 := Polynomial.derivative_eq_zero.mp h3
    rw [Polynomial.eq_C_of_natDegree_eq_zero h4] at h ⊢
    rw [const_case _ q h, map_zero]

end OMA.P350532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro H
  have H1 := H ℚ 2 !![PowerSeries.exp ℚ, -1; 0, 0] ?_ ![1, PowerSeries.exp ℚ] ?_
  · have := congrFun H1 0
    simp at this
  · intro v hv
    have h0 := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have h1 : (v 0 : PowerSeries ℚ) * PowerSeries.exp ℚ = v 1 := by
      rw [mul_comm]; linear_combination h0
    have h2 := OMA.P350532.key _ _ _ le_rfl h1
    rw [h2] at h1
    simp at h1
    funext i
    fin_cases i
    · exact h2
    · simpa using h1.symm
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
