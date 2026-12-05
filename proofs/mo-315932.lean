import OMAStatements.S_mo_315932

open OMA.S_mo_315932

theorem OMA.solution : type_of% @OMA.S_mo_315932.main := by
  constructor
  · have hderiv (x v : Jet) :
        fderiv ℝ (fun y => contact y v) x = -(v.1 • dp) := by
      have h := (hasFDerivAt_const v.2.1 x).sub (dp.hasFDerivAt.const_mul v.1)
      have hfun : (fun y => contact y v) = ((fun _ : Jet => v.2.1) - fun y => v.1 * dp y) := by
        funext y
        change v.2.1 - y.2.2 * v.1 = v.2.1 - v.1 * y.2.2
        ring
      rw [hfun, h.fderiv, zero_sub]
    have hexterior (x v w : Jet) :
        exterior x v w = -(w.1 * v.2.2) + v.1 * w.2.2 := by
      rw [exterior, hderiv, hderiv]
      change -(w.1 * v.2.2) - -(v.1 * w.2.2) = _
      ring
    refine ⟨collapse.contDiff, fun _ => rfl, ?_, ?_, ?_⟩
    · intro x
      refine ⟨(0, 1, 0), (1, 0, 0), (0, 0, 1), ?_⟩
      simp only [contactVolume, hexterior]
      change (1 - x.2.2 * 0) * (-(0 * 0) + 1 * 1) -
        (0 - x.2.2 * 1) * (-(0 * 0) + 0 * 1) +
        (0 - x.2.2 * 0) * (-(1 * 0) + 0 * 0) ≠ 0
      norm_num
    · have h : deriv lagrangian = fun p => p := by
        funext p
        change deriv (fun t : ℝ => t ^ 2 / 2) p = p
        rw [deriv_div_const]
        rw [deriv_pow_field]
        ring
      rw [h]
      intro p
      exact deriv_id p
    · intro x
      rw [collapse.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      change 0 - (0 : ℝ) * v.1 = 0
      ring
  · intro U W _ _ _ _ T F G _ _ hmap hdim
    let f : F →ₗ[ℝ] G := (T.dualMap.comp F.subtype).codRestrict G (fun w => by
      rw [← hmap]
      exact Submodule.mem_map_of_mem w.property)
    have hsurj : Function.Surjective f := by
      intro g
      have hg : (g : Module.Dual ℝ U) ∈ F.map T.dualMap := by
        rw [hmap]
        exact g.property
      obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hg
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      exact he
    have hinj : Function.Injective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (K := ℝ) (V := F) (V₂ := G) (f := f) hdim).mpr hsurj
    exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩
