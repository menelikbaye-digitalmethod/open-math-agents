import OMAStatements.S_mo_332533

open Set MeasureTheory OMA.S_mo_332533

private lemma aff_sob (c : ℝ) (L : Space 1 →L[ℝ] ℝ) :
    sobolev (fun x => c + L x) (fun _ i => L (Pi.single i 1)) := by
  let f (x : Space 1) := c + L x
  have hf : Continuous f := continuous_const.add L.continuous
  have hd (x : Space 1) : HasFDerivAt f L x := by
    rw [show L = 0 + L by simp]; exact (hasFDerivAt_const c x).add L.hasFDerivAt
  refine ⟨⟨hf.aestronglyMeasurable, (hf.pow 2).locallyIntegrable⟩, fun i =>
    ⟨⟨continuous_const.aestronglyMeasurable, (continuous_const.pow 2).locallyIntegrable⟩, fun φ hφ hc => ?_⟩⟩
  let e : Space 1 := Pi.single i 1
  have hfe (x : Space 1) : fderiv ℝ f x e = L e := by rw [(hd x).fderiv]
  have h1 : Integrable (fun x => L e * φ x) :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simpa only [f, e, hfe] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (by simpa only [e, hfe] using h1)
    ((hf.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_left)
    ((hf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hd x).differentiableAt) (fun x _ => hφ.differentiable (by simp) x)

private lemma fails (b : Bool) : ¬ positiveForSmall b := fun h => by
  obtain ⟨δ, hδ, hall⟩ := h 1 1 one_pos
  let ε := δ / 2
  let L : Space 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let u (x : Space 1) := (1 - ε) + (0 : Space 1 →L[ℝ] ℝ) x
  let v (x : Space 1) := (0 : ℝ) + L x
  let du : Space 1 → Space 1 := fun _ i => (0 : Space 1 →L[ℝ] ℝ) (Pi.single i 1)
  let dv : Space 1 → Space 1 := fun _ i => L (Pi.single i 1)
  have hL0 : L (Pi.single 0 1) = -1 := by norm_num [L, Pi.single_apply]
  have hv1 : volume.real (Icc (0 : Space 1) fun _ => (1 : ℝ)) = 1 := by simp [Measure.real, Real.volume_Icc_pi]
  have hc : constraint 1 u dv = ε := by
    have : (fun x : Space 1 => dv x 0 * (u x - 1)) = fun _ => ε := by ext x; simp [u, dv, hL0]
    simp [constraint, this, hv1]
  have hp := hall ε (by dsimp [ε]; linarith) (by dsimp [ε]; linarith) u v du dv
    (fun _ => rfl) (fun x => by simp [v, L]) (aff_sob (1 - ε) 0) (aff_sob 0 L) hc
  have hE : energy b 1 u du dv = -1 / Real.sqrt 2 * ε ^ 2 := by
    have : (fun x : Space 1 => (if b then ∑ i : Fin 2, (du x i) ^ 2 else (du x 0) ^ 2) / 2 +
        dv x 0 / Real.sqrt 2 * (u x - 1) ^ 2) = fun _ => -1 / Real.sqrt 2 * ε ^ 2 := by
      ext x; cases b <;> simp [u, du, dv, hL0]
    rw [energy, this, setIntegral_const, smul_eq_mul, hv1, one_mul]
  rw [hE] at hp
  exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sq_nonneg _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332533.main) := fun h => h.elim (fails false) (fails true)
