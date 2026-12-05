import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H1`: packages the real-valued kernel
`f : ℝ → ℝ` into a self-dual `WeakFEPair ℂ` satisfying `IsStrongFEPair`, converts polynomial
decay `|f x| * x ^ m ≤ C` on `[1, ∞)` into `=O[atTop] (· ^ r)` for all `r : ℝ`, upgrades
`Differentiable ℂ L` to `HasseWeil.HasAnalyticContinuation`, and identifies `P.Λ = mellin P.f`
via `IsStrongFEPair.Λ_eq`. -/

private lemma isBigO_atTop_of_poly_decay (f : ℝ → ℝ)
    (hdec : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun x : ℝ => (f x : ℂ) - 0) (fun x : ℝ => x ^ r) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (-r)
  obtain ⟨C, hC0, hC⟩ := hdec m
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Filter.Ici_mem_atTop (1 : ℝ)) fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxm : 0 < x ^ m := pow_pos hx0 m
  have h1 : |f x| ≤ C / x ^ m := (le_div_iff₀ hxm).mpr (hC x hx)
  have h2 : C / x ^ m = C * x ^ (-(m : ℝ)) := by
    rw [div_eq_mul_inv, Real.rpow_neg hx0.le, Real.rpow_natCast]
  have h3 : x ^ (-(m : ℝ)) ≤ x ^ r :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h4 : ‖(f x : ℂ) - 0‖ = |f x| := by
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
  have h5 : ‖x ^ r‖ = x ^ r := Real.norm_of_nonneg (Real.rpow_nonneg hx0.le r)
  rw [h4, h5]
  exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hC0)

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H1 := by
  intro h2 E hE
  obtain ⟨N, L, f, ε, hN, hε, hL_diff, hL_eq, hf_int, hfeq, hdec, hmellin⟩ := h2 E
  have hf_intC : MeasureTheory.LocallyIntegrableOn (fun t : ℝ => (f t : ℂ)) (Set.Ioi 0) :=
    ContinuousLinearMap.locallyIntegrableOn_comp Complex.ofRealCLM hf_int
  have hεC : (ε : ℂ) ≠ 0 := by
    rcases hε with h1 | h1
    · rw [h1]
      norm_num
    · rw [h1]
      norm_num
  let P : WeakFEPair ℂ :=
    { f := fun t : ℝ => (f t : ℂ)
      g := fun t : ℝ => (f t : ℂ)
      k := 2
      ε := (ε : ℂ)
      f₀ := 0
      g₀ := 0
      hf_int := hf_intC
      hg_int := hf_intC
      hk := by norm_num
      hε := hεC
      h_feq := fun x hx => by
        have hx0 : 0 < x := hx
        simp only [smul_eq_mul, Real.rpow_two]
        rw [hfeq x hx0]
        push_cast
        ring
      hf_top := isBigO_atTop_of_poly_decay f hdec
      hg_top := isBigO_atTop_of_poly_decay f hdec }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hL_an : HasseWeil.HasAnalyticContinuation E L :=
    ⟨fun z => Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.of_forall hL_diff),
      hL_eq⟩
  have hΛ : P.Λ =
      (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)) * L := by
    ext s
    rw [congr_fun hP.Λ_eq s]
    exact hmellin s
  exact ⟨N, L, P, hN, hL_an, hP, rfl, rfl, hΛ, fun t _ => Complex.ofReal_im (f t)⟩
