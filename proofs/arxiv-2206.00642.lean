import OMAStatements.S_arxiv_2206_00642
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J hJ k
  choose P hP using hJ
  induction k with
  | zero =>
    intro n
    refine ⟨Polynomial.C (if n = 0 then 1 else 0), fun m _ => ?_⟩
    rw [pow_zero, coeff_one, Polynomial.eval_C]
  | succ k ih =>
    intro n
    choose Q hQ using ih
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q p.1 * P p.2, fun m hm => ?_⟩
    rw [pow_succ, coeff_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, hQ _ m hm, hP _ m hm]
