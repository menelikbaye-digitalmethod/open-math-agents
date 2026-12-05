import OMAStatements.S_mo_265224

open OMA.S_mo_265224 Set Filter Topology MeasureTheory
open scoped ContDiff
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265224.main) := by
  intro claim
  let s : ℕ → ℝ := fun n => -(1 / ((n : ℝ) + 1))
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  let Z := insert (0 : ℝ) (range s)
  have hZ : IsClosed Z := hs.isCompact_insert_range.isClosed
  have hnull : volume Z = 0 := ((countable_range s).insert 0).measure_zero _
  obtain ⟨g, hsup, hg, hr⟩ := hZ.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hnon : ∀ x, 0 ≤ g x := fun x => (hr (mem_range_self x)).1
  have hg0 (n : ℕ) : g (s n) = 0 := by
    by_contra hn
    have hm : s n ∈ Function.support g := hn
    rw [hsup] at hm
    exact hm (mem_insert_of_mem _ (mem_range_self n))
  let prim : (ℝ → ℝ) → ℝ → ℝ := fun f t => ∫ z in (0 : ℝ)..t, f z
  have hprim (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
      HasDerivAt (prim f) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hsm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim f) := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hprim _ hf.continuous t).differentiableAt,
      by rwa [show deriv (prim f) = f from funext fun t => (hprim _ hf.continuous t).deriv]⟩
  let v : ℝ → ℝ := fun t => 1 - prim g t
  have hv : ContDiff ℝ ∞ v := contDiff_const.sub (hsm _ hg)
  have hv' (t : ℝ) : deriv v t = -g t := by
    simpa [v] using (hprim g hg.continuous t).deriv
  let y := prim v
  have hy : ContDiff ℝ ∞ y := hsm _ hv
  have hy' : deriv y = v := funext fun t => (hprim _ hv.continuous t).deriv
  have hv0 : v 0 = 1 := by simp [v, prim]
  have hvpos {t : ℝ} (ht : t < 0) : 1 < v t := by
    have hp : 0 < ∫ z in t..0, g z := by
      apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hnon) (hg.continuous.intervalIntegrable _ _)).2
      refine ⟨ht, ?_⟩
      rw [hsup, inter_comm, ← sdiff_eq, measure_sdiff_null hnull]
      exact ((Measure.measure_Ioo_pos volume).2 ht).trans_le (measure_mono Ioo_subset_Ioc_self)
    change 1 < 1 - ∫ z in (0 : ℝ)..t, g z
    rw [intervalIntegral.integral_symm]
    linarith
  have h := claim univ inferInstance id y contDiff_id.contDiffOn hy.contDiffOn
    (by intro t _; left; simp) 0 (mem_univ _) 1 zero_lt_one (subset_univ _)
    (by simp [speedSq, hy', hv0])
    (by
      intro t ht
      have hgt := hvpos ht.2
      simp [speedSq, hy']
      nlinarith)
  have hsleft : Tendsto s atTop (𝓝[<] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hs, .of_forall fun n => by change -(1 / ((n : ℝ) + 1)) < 0; exact neg_neg_of_pos (by positivity)⟩
  obtain ⟨n, hn⟩ := ((h.comp hsleft).eventually (eventually_ge_atTop (1 : ℝ))).exists
  change 1 ≤ |curvature univ id y (s n)| at hn
  simp [curvature, hy', hv', hg0] at hn
  linarith
