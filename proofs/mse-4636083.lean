import OMAStatements.S_mse_4636083

open Matrix GeneralLinearGroup in
theorem OMA.solution : type_of% @OMA.S_mse_4636083.main := by
  let φ : GL (Fin 2) ℚ →* GL (Fin 2) ℚ := MonoidHom.mk' (fun g => mkOfDetNeZero (g.1.det • g.1) (by simp [g.det_ne_zero]))
    fun g k => Units.ext (by simp [mkOfDetNeZero, det_mul, smul_smul, mul_comm])
  have h3 : ∀ g, (φ g).1.det = g.1.det ^ 3 := fun g => by simp [φ, mkOfDetNeZero]; ring
  refine ⟨ℚ, _, inferInstance, 2, le_rfl, φ.range, lt_top_iff_ne_top.2 fun h => ?_, ⟨(MonoidHom.ofInjective (f := φ) fun g k e => Units.ext ?_).symm⟩⟩
  · obtain ⟨g, e⟩ := h ▸ Subgroup.mem_top (mkOfDetNeZero !![2, 0; 0, 1] (by simp))
    have := congrArg (padicValRat 2) ((h3 g).symm.trans (congrArg (·.1.det) e))
    have t := padicValRat.self (p := 2) one_lt_two
    simp [mkOfDetNeZero] at this t
    omega
  · have d := (by decide : Odd 3).pow_inj.1 ((h3 g).symm.trans (e ▸ h3 k))
    simpa [φ, mkOfDetNeZero, d, k.det_ne_zero] using congrArg Units.val e
