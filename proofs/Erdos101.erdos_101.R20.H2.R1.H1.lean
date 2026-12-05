import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1
import Mathlib

/-! The six quadratic monomials give independent restrictions. Any relation
would vanish on three full four-point lines, contradicting the polynomial
line bound in the registered parent. -/

open MvPolynomial EuclideanGeometry Finset
open scoped Classical
noncomputable section

private def powers : Fin 6 → Fin 2 → ℕ :=
  ![![0,0], ![1,0], ![0,1], ![2,0], ![1,1], ![0,2]]

private def exponent (i : Fin 6) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (powers i)

private theorem distinct_exponents : Function.Injective exponent := by
  intro i j h
  have e : powers i = powers j := Finsupp.equivFunOnFinite.symm.injective h
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  fin_cases i <;> fin_cases j <;> norm_num [powers] at *

private theorem degree_bound (i : Fin 6) (a : ℝ) :
    (monomial (exponent i) a).totalDegree ≤ 2 := by
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  fin_cases i <;> norm_num [exponent,powers]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R1.H1 := by
  classical
  refine ⟨fun j p => eval (fun i => p i) (monomial (exponent j) (1 : ℝ)), ?_, ?_⟩
  · intro T j L hL
    exact ⟨_, degree_bound j 1, fun _ _ _ => rfl⟩
  · intro T A hthree hlines a hvan
    let P : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (exponent j) (a j)
    have hdeg : P.totalDegree ≤ 2 :=
      totalDegree_finsetSum_le (fun j _ => degree_bound j (a j))
    have hzero (p : ℝ²) (hp : p ∈ T) : eval (fun i => p i) P = 0 := by
      simpa [P, eval_sum, eval_monomial] using hvan p hp
    have hz : P = 0 := by
      by_contra hn
      have h := OMA.R_Erdos101_erdos_101_R20_H2_R1.four_lines_le_deg_of_deg_le_three
        hlines hn (by decide : 2 ≤ 3) hdeg
      rw [filter_eq_self.mpr (fun _ _ p hp _ => hzero p hp)] at h
      omega
    funext j
    have h := congrArg (coeff (exponent j)) hz
    simpa [P, coeff_sum, coeff_monomial, distinct_exponents.eq_iff] using h
