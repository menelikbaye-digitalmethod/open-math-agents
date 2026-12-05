import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H2.R1.H1`

Proves Schwarz reflection (`Z (star s) = star (Z s)` for `s ≠ 1`) for every Dedekind zeta
continuation `Z` of a number field `K`. Conjugating the Dirichlet series `NumberField.dedekindZeta`
term-by-term shows `star ∘ Z ∘ star` agrees with `Z` on `1 < Re s`, and the identity theorem on
the connected open set `ℂ \ {1}` extends the equality to all `s ≠ 1`.
-/

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1.H1 := by
  intro K _ _ Z hZ s hs
  let G : ℂ → ℂ := starRingEnd ℂ ∘ Z ∘ starRingEnd ℂ
  have hG : DifferentiableOn ℂ G ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hcz : starRingEnd ℂ z ∈ ({1}ᶜ : Set ℂ) := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h1
      apply hz
      simpa using congrArg (starRingEnd ℂ) h1
    exact (differentiableAt_conj_conj_iff.mpr
      (hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds hcz))).differentiableWithinAt
  have hded : ∀ z : ℂ,
      NumberField.dedekindZeta K (starRingEnd ℂ z) =
        starRingEnd ℂ (NumberField.dedekindZeta K z) := by
    intro z
    unfold NumberField.dedekindZeta LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, map_natCast]
      have harg : (n : ℂ).arg ≠ Real.pi := by
        have h0 : ((n : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)
        rw [Complex.ofReal_natCast] at h0
        rw [h0]
        exact Real.pi_ne_zero.symm
      rw [Complex.cpow_conj (n : ℂ) z harg, map_natCast]
  have heq : Set.EqOn G Z ({1}ᶜ : Set ℂ) := by
    apply (hG.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
        (1 : ℂ)).isPreconnected
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    change starRingEnd ℂ (Z (starRingEnd ℂ z)) = Z z
    rw [hZ.2 (starRingEnd ℂ z) hcz, hZ.2 z hz, hded z, Complex.conj_conj]
  have hs' : G s = Z s := heq (show s ∈ ({1}ᶜ : Set ℂ) from hs)
  have hres := congrArg (starRingEnd ℂ) hs'
  simpa [G, Complex.star_def] using hres
