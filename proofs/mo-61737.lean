import OMAStatements.S_mo_61737



open OMA.S_mo_61737

theorem OMA.solution : type_of% @OMA.S_mo_61737.main := by
  intro Y hY
  have hpos : ∀ t : ℝ, 0 < t → rhoExt Y t = Y * t := by
    intro t ht
    simp [rhoExt, boundaryCurve, rho, ht, div_eq_mul_inv]
  refine ⟨?_, ?_, hpos, ?_, ?_⟩
  · intro z
    simp [rho, u, div_eq_mul_inv]
  · intro t ht
    simp [rhoExt, ht]
  · have hrho : rhoExt Y = fun t : ℝ => Y * t := by
      funext t
      by_cases ht : 0 < t
      · exact hpos t ht
      · simp [rhoExt, ht]
    rw [hrho]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Y
  · exact ne_of_gt hY
