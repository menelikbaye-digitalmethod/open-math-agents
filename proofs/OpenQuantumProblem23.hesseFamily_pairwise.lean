import FormalConjectures.OpenQuantumProblems.«23»

/-! Evaluate the three coordinates and normalize the resulting real polynomial.
The original proof is by @HudZah with a prior coordinate certificate by @joshuadc11. -/

open OpenQuantumProblem23 Complex Real

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hesseFamily_pairwise := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three] <;>
    simp [normSq_apply, ω, sicOverlapSq, sq] at * <;>
    ring_nf <;> norm_num [hesseS, sqrt_eq_rpow, ← rpow_mul_natCast]
