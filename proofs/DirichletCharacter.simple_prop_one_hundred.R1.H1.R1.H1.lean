import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H1`

We prove all four classical properties of primitive Dirichlet L-functions:
1. **No primitive character mod `2`**: every unit in `ZMod 2` equals `1`, forcing `χ = 1` and
   conductor `1 ≠ 2`.
2. **Primitivity of `χ⁻¹`**: directly from `DirichletCharacter.conductor_inv`.
3. **Functional-equation zero reflection `(s, χ) ↦ (1 - s, χ⁻¹)` on `0 < s.re < 1`**:
   - For `0 < s.re`, `gammaFactor χ s` equals `Gammaℝ s` (if `χ.Even`) or `Gammaℝ (s + 1)` (if
     `χ.Odd`), both strictly nonzero by `Complex.Gammaℝ_ne_zero_of_re_pos`.
   - Hence `LFunction χ s = 0` forces `completedLFunction χ s = 0`.
   - By `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` applied to `χ⁻¹` (with
     `(χ⁻¹)⁻¹ = χ`), `completedLFunction χ⁻¹ (1 - s) = 0`, whence `LFunction χ⁻¹ (1 - s) = 0`.
4. **Conjugate symmetry on `{1}ᶜ`**: analytic continuation on the preconnected open domain `{1}ᶜ`
   from `{z | 1 < z.re}`, where `LFunction χ⁻¹ (star z) = star (LFunction χ z)` term-by-term.
-/

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    have htriv : χ = 1 := by
      apply MulChar.ext
      intro a
      have ha : a = 1 := by
        apply Units.ext
        have hlt : a.val.val < 2 := a.val.isLt
        have h01 : a.val.val = 0 ∨ a.val.val = 1 := by omega
        rcases h01 with h0 | h1
        · have hv0 : a.val = 0 := Fin.ext h0
          have hmul := a.val_inv
          rw [hv0, zero_mul] at hmul
          exact absurd hmul zero_ne_one
        · exact Fin.ext h1
      rw [ha]
      simp
    rw [DirichletCharacter.isPrimitive_def, htriv, DirichletCharacter.conductor_one] at hχ
    omega
  · intro M _ χ hχ
    have hinv_prim : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    refine ⟨hinv_prim, ?_, ?_⟩
    · intro s hs_pos hs_lt hs0
      have hs_ne0 : s ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hs_pos
        linarith
      have hgamma_ne0 : DirichletCharacter.gammaFactor χ s ≠ 0 := by
        rcases χ.even_or_odd with hev | hodd
        · rw [hev.gammaFactor_def]
          exact Complex.Gammaℝ_ne_zero_of_re_pos hs_pos
        · rw [hodd.gammaFactor_def]
          have hre : 0 < (s + 1).re := by
            simp only [Complex.add_re, Complex.one_re]
            linarith
          exact Complex.Gammaℝ_ne_zero_of_re_pos hre
      have hcomp : DirichletCharacter.completedLFunction χ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne0)] at hs0
        exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
      have hcomp_ref : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
        rw [DirichletCharacter.IsPrimitive.completedLFunction_one_sub hinv_prim s, inv_inv, hcomp,
          mul_zero]
      have h1s_ne0 : 1 - s ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne0),
        hcomp_ref, zero_div]
    · intro s hs1
      have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two
      have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
      have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        norm_num
      have hf : AnalyticOnNhd ℂ (fun z : ℂ => χ⁻¹.LFunction z) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        exact (DirichletCharacter.differentiableAt_LFunction χ⁻¹ z (Or.inl hz)).differentiableWithinAt
      have hg : AnalyticOnNhd ℂ ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) ({1}ᶜ : Set ℂ) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
        refine (differentiableAt_conj_conj_iff.mpr ?_).differentiableWithinAt
        refine DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z) (Or.inl ?_)
        intro h1
        have h1' : z = 1 := by simpa using congrArg (starRingEnd ℂ) h1
        exact hz h1'
      have hev : (fun z : ℂ => χ⁻¹.LFunction z) =ᶠ[nhds (2 : ℂ)]
          ((starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ)) := by
        have hU : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (1 : ℝ) < (2 : ℂ).re)
        filter_upwards [hU] with z hz
        have hz' : 1 < (starRingEnd ℂ z).re := by
          rw [Complex.conj_re]
          exact hz
        simp only [Function.comp_apply]
        rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
          DirichletCharacter.LFunction_eq_LSeries χ hz']
        rw [LSeries, LSeries, Complex.conj_tsum]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · rw [LSeries.term_zero, LSeries.term_zero, map_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
          have hnum : starRingEnd ℂ (χ (n : ZMod M)) = χ⁻¹ (n : ZMod M) :=
            MulChar.star_apply' χ (n : ZMod M)
          have harg : (n : ℂ).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Real.pi_ne_zero.symm
          have hden : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ z)) = (n : ℂ) ^ z := by
            have hcp := Complex.conj_cpow (n : ℂ) z harg
            rw [map_natCast] at hcp
            exact hcp.symm
          rw [hnum, hden]
      have hs1_star : starRingEnd ℂ s ∈ ({1}ᶜ : Set ℂ) := by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h1
        have h1' : s = 1 := by simpa using congrArg (starRingEnd ℂ) h1
        exact hs1 h1'
      have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hpc h2mem hev hs1_star
      simpa only [Function.comp_apply, Complex.conj_conj] using hEq
