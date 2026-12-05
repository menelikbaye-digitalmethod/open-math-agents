import FormalConjectures.OpenQuantumProblems.«23»

/-! Normalize the real polynomial before evaluating the powers of the amplitudes.
Original proof by @iskan-ai with prior shortenings by @jacklarmer, @suii00, and @AlfredMelson. -/

open OpenQuantumProblem23 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, pow_two, ω, sicOverlapSq,
      tetraA, tetraB, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast]
