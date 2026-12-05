import OMAStatements.S_mo_272754

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_272754.main := by
  intro n U
  apply eq_bot_iff.mpr
  intro f hf
  rw [Ideal.mem_bot]
  ext x
  let ev : C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
  change f ∈ RingHom.ker ev
  exact Ideal.mem_sInf.mp hf ⟨bot_le,
    RingHom.ker_isMaximal_of_surjective ev (fun r => ⟨ContMDiffMap.const r, rfl⟩)⟩
