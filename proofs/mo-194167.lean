import OMAStatements.S_mo_194167

theorem OMA.solution : type_of% @OMA.S_mo_194167.main := by
  intro 𝕜 X Y _ _ _ _ _ _ _ h
  rcases subsingleton_or_nontrivial X with hX | hX
  · let Z : Submodule 𝕜 Y := ⊥
    have hZ : IsClosed (Z : Set Y) := by
      change IsClosed ((⊥ : Submodule 𝕜 Y) : Set Y)
      simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set Y))
    exact ⟨Z, hZ, ⟨{
      toLinearEquiv := LinearEquiv.ofSubsingleton X Z
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }⟩⟩
  rcases h with ⟨A, _, e, he⟩
  let φ : (X →L[𝕜] X) →L[𝕜] (Y →L[𝕜] Y) :=
    A.toSubmodule.subtypeL.comp e.toContinuousLinearMap
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  have hφ_mul (a b : X →L[𝕜] X) : φ (a * b) = φ a * φ b :=
    congrArg (fun c : A => (c : Y →L[𝕜] Y)) (he a b)
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  obtain ⟨g, _, hgu⟩ := exists_dual_vector'' 𝕜 u
  have hgu_ne : g u ≠ 0 := by
    rw [hgu]
    exact_mod_cast norm_ne_zero_iff.mpr hu
  have hP : φ (g.smulRight u) ≠ 0 := by
    intro hzero
    have hz : g.smulRight u = 0 := hφ (hzero.trans φ.map_zero.symm)
    have hz' : g u • u = 0 := DFunLike.congr_fun hz u
    exact (smul_ne_zero hgu_ne hu) hz'
  obtain ⟨w, hw⟩ : ∃ w : Y, φ (g.smulRight u) w ≠ 0 := by
    by_contra! hall
    apply hP
    ext y
    exact hall y
  let y₀ : Y := φ (g.smulRight u) w
  have hy₀ : 0 < ‖y₀‖ := norm_pos_iff.mpr hw
  let T : X →L[𝕜] Y :=
    (ContinuousLinearMap.apply 𝕜 Y w).comp
      (φ.comp (ContinuousLinearMap.smulRightL 𝕜 X X g))
  have htest (x : X) (ℓ : StrongDual 𝕜 X) :
      φ (ℓ.smulRight u) (T x) = ℓ x • y₀ := by
    have hprod : ℓ.smulRight u * g.smulRight x = ℓ x • g.smulRight u := by
      ext z
      change ℓ (g z • x) • u = ℓ x • (g z • u)
      rw [map_smul, smul_smul]
      change (g z * ℓ x) • u = (ℓ x * g z) • u
      rw [mul_comm (g z) (ℓ x)]
    change φ (ℓ.smulRight u) (φ (g.smulRight x) w) = ℓ x • y₀
    rw [← mul_apply_eq_comp, ← hφ_mul, hprod, map_smul]
    rfl
  let K : NNReal := ⟨‖φ‖ * ‖u‖ / ‖y₀‖, by positivity⟩
  have hbound (x : X) : ‖x‖ ≤ (K : ℝ) * ‖T x‖ := by
    obtain ⟨ℓ, hℓ, hℓx⟩ := exists_dual_vector'' 𝕜 x
    have hℓu : ‖ℓ.smulRight u‖ ≤ ‖u‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓ (norm_nonneg u)
    change ‖x‖ ≤ (‖φ‖ * ‖u‖ / ‖y₀‖) * ‖T x‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hy₀]
    calc
      ‖x‖ * ‖y₀‖ = ‖ℓ x • y₀‖ := by
        rw [norm_smul, hℓx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
      _ = ‖φ (ℓ.smulRight u) (T x)‖ := by rw [htest]
      _ ≤ ‖φ (ℓ.smulRight u)‖ * ‖T x‖ := (φ (ℓ.smulRight u)).le_opNorm _
      _ ≤ (‖φ‖ * ‖u‖) * ‖T x‖ :=
        mul_le_mul_of_nonneg_right
          ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hℓu (norm_nonneg φ)))
          (norm_nonneg _)
  have hanti : AntilipschitzWith K T :=
    AntilipschitzWith.of_le_mul_dist fun x z => by
      simpa only [dist_eq_norm, map_sub] using hbound (x - z)
  have hclosed := hanti.isClosed_range T.uniformContinuous
  exact ⟨T.range, hclosed, ⟨T.equivRange hanti.injective hclosed⟩⟩
