import FormalConjectures.OpenQuantumProblems.«23»

/-! Use the Hesse overlap proof by @joshuadc11, which identifies the square
of the cube root with its complex conjugate before expanding coordinates.
The first proof is credited to @jlgmaarav. Earlier revisions: @MMexicann and @jacklarmer. -/

open OpenQuantumProblem23

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  refine ⟨hesseFamily, hesseFamily_normalized, fun i j hij => ?_⟩
  have hr2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have fourth (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
  have hw2 : ω ^ 2 = star ω := by
    apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith [hr2]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three, hw2] <;>
    simp [Complex.normSq_apply, ω, sicOverlapSq] <;>
    ring_nf <;> norm_num [fourth, hesseS, Real.sq_sqrt]
