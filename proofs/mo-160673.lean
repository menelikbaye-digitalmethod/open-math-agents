import OMAStatements.S_mo_160673

-- Problem: Question in Wainwright's paper about signed support recovery in lasso
-- Upstream: formal-conjectures statements/mo-160673.lean:0 (declaration OMA.S_mo_160673.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The instance: n = p = 1, X = [1], beta-star = (1), w = 0, lambda = 1, S = {0},
-- beta-hat = 0, z-hat = (1). The restricted Lasso objective is (1/2)(1 - b)^2 + |b|,
-- minimised at b = 0; the zero-subgradient equation reads (0 - 1) + 1 = 0, and z = 1 is an
-- allowed subgradient of |.| at 0. Yet sign(beta-hat 0) = 0 while sign(beta-star 0) = 1.
theorem OMA.solution : type_of% @OMA.S_mo_160673.main := by
  refine ⟨1, 1, !![1], ![1], 0, 1, {0}, 0, ![1], Nat.one_pos, one_pos, ?_, ?_, ?_⟩
  · -- S is exactly the support of beta-star
    intro j
    fin_cases j
    simp
  · refine ⟨fun j _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · -- optimality: 1/2 <= (1/2)(1 - b)^2 + |b|
      intro β _
      have key : (1 : ℝ) / 2 ≤ 1 / 2 * (1 - β 0) ^ 2 + |β 0| := by
        nlinarith [sq_nonneg (β 0), le_abs_self (β 0)]
      simpa [OMA.S_mo_160673.lassoObj, Matrix.mulVec, dotProduct] using key
    · -- z-hat 0 = 1 is a subgradient of |.| at 0
      intro i _
      simp [OMA.S_mo_160673.SubgradAbs]
    · -- zero-subgradient equation: (0 - 1) + 1 = 0
      intro j
      fin_cases j
      simp [Matrix.mulVec, dotProduct]
    · -- strict dual feasibility is vacuous: S is everything
      intro j hj
      exact absurd (Finset.mem_singleton.2 (Subsingleton.elim j 0)) hj
    · -- sign consistency: z-hat 0 = 1 = sign 1
      intro i _
      fin_cases i
      simp
  · -- the signs differ at coordinate 0: sign 0 = 0, sign 1 = 1
    exact ⟨0, by simp⟩
