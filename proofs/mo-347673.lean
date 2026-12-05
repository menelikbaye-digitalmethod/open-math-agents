import OMAStatements.S_mo_347673

theorem OMA.solution : type_of% @OMA.S_mo_347673.main := by
  intro 𝕜 _ X _ _ _ hsurj
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hconv : Convex ℝ (Metric.closedBall (0 : X) 1) := convex_closedBall _ _
  have hcl : closure (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) =
      toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1 := by
    rw [← hconv.toWeakSpace_closure 𝕜, Metric.isClosed_closedBall.closure_eq]
  rw [← hcl]
  apply NormedSpace.isCompact_closure_of_isBounded
  · have : (toWeakSpace 𝕜 X ⁻¹' (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)) =
        Metric.closedBall (0 : X) 1 := (toWeakSpace 𝕜 X).injective.preimage_image _
    rw [this]; exact Metric.isBounded_closedBall
  · intro y _
    obtain ⟨x, hx⟩ := hsurj (StrongDual.toWeakDual.symm y)
    refine ⟨toWeakSpace 𝕜 X x, ?_⟩
    apply DFunLike.ext
    intro f
    have h := congrArg (fun g => g f) hx
    simp only [NormedSpace.dual_def] at h
    change f x = y f
    exact h
