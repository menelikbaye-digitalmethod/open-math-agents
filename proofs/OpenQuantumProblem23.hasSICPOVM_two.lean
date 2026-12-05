import FormalConjectures.OpenQuantumProblems.«23»

open OpenQuantumProblem23 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_two := by
  refine ⟨_, qubitSICFamily_normalized, fun i j h => ?_⟩
  have a : tetraA ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have b : tetraB ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have c := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r : ω.re = -1 / 2 := by simp [ω]
  have m : ω.im = √3 / 2 := by simp [ω]
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, sq, r, m, sicOverlapSq] <;>
    ring_nf <;> simp [a, b, c, show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 ∧ x ^ 6 = (x ^ 2) ^ 3 from fun _ => ⟨by ring, by ring⟩] <;> norm_num
