import FormalConjectures.ErdosProblems.«1048»

/-! The connected components of the lemniscates of $z^n-r^n$ shrink for $r>1$. -/

-- Problem: Erdős Problem 1048 — pommerenke diam tendsto zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1048.lean:79 (declaration Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero)
-- Credit: @samuelkahessay (shorter proof; original by @michielkosters)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero := by
  classical
  intro r hr ε hε
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  -- The normalized powers approach 1 uniformly on the level set. Joint continuity
  -- at (1, 0) then puts their principal n-th roots uniformly close to 1.
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (continuousAt_cpow (p := (1, 0)) Complex.one_mem_slitPlane)
    (ε / 3 / r) (by positivity)
  have hpow := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr)).eventually_lt_const
    (lt_min hδ zero_lt_one)
  filter_upwards [Filter.eventually_gt_atTop 0, hpow,
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ] with n hn hsmall hinv
  intro f hf z _hz
  let S := connectedComponentIn (Erdos1043.levelSet f) z
  let p (w : ℂ) := w ^ n / (r : ℂ) ^ n
  have near {w} (hw : w ∈ S) : dist (p w) 1 < min δ 1 := by
    have hw' := connectedComponentIn_subset _ _ hw
    have he : ‖w ^ n - (r : ℂ) ^ n‖ ≤ 1 := by
      simpa [Erdos1043.levelSet, hf] using hw'
    rw [dist_eq_norm, show p w - 1 = (w ^ n - (r : ℂ) ^ n) / (r : ℂ) ^ n by
      simp [p, sub_div, hrC], norm_div, norm_pow, Complex.norm_of_nonneg hr₀.le]
    exact (div_le_div_of_nonneg_right he (pow_nonneg hr₀.le n)).trans_lt (by simpa using hsmall)
  have slit {w} (hw : w ∈ S) : p w ∈ Complex.slitPlane :=
    Complex.ball_one_subset_slitPlane ((near hw).trans_le (min_le_right _ _))
  let root (w : ℂ) := p w ^ (n : ℂ)⁻¹
  have hroot {w} (hw : w ∈ S) : root w ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (slit hw)))
  -- Removing the principal root leaves a continuous choice among the roots of f.
  let center (w : ℂ) := w / root w
  have hcenter {w} (hw : w ∈ S) : center w ^ n = (r : ℂ) ^ n := by
    have hp := Complex.slitPlane_ne_zero (slit hw)
    change (w / root w) ^ n = _
    rw [div_pow, show root w ^ n = p w from Complex.cpow_nat_inv_pow _ hn.ne']
    exact (div_eq_iff hp).2 (mul_div_cancel₀ _ (pow_ne_zero n hrC)).symm
  have hc : ContinuousOn center S := by
    apply continuousOn_id.div
    · exact ((continuous_id.pow n).div_const _).continuousOn.cpow_const (fun _ hw => slit hw)
    · exact fun _ hw => hroot hw
  have same {x y} (hx : x ∈ S) (hy : y ∈ S) : center x = center y := by
    apply isPreconnected_connectedComponentIn.constant_of_mapsTo
      (Polynomial.nthRootsFinset n ((r : ℂ) ^ n)).finite_toSet.isDiscrete hc _ hx hy
    exact fun w hw => (Polynomial.mem_nthRootsFinset hn _).2 (hcenter hw)
  have radius {w} (hw : w ∈ S) : dist w (center w) < ε / 3 := by
    have hnorm : ‖center w‖ = r := (pow_left_inj₀ (norm_nonneg _) hr₀.le hn.ne').mp (by
      simpa only [norm_pow, Complex.norm_of_nonneg hr₀.le] using congrArg norm (hcenter hw))
    have hd : dist (p w, (n : ℂ)⁻¹) (1, 0) < δ :=
      max_lt ((near hw).trans_le (min_le_left _ _)) (by simpa using hinv)
    have hdist : ‖root w - 1‖ < ε / 3 / r := by
      simpa [root, dist_eq_norm] using hclose hd
    have hfactor : center w * root w = w := div_mul_cancel₀ _ (hroot hw)
    calc dist w (center w) = ‖center w * (root w - 1)‖ := by rw [dist_eq_norm, mul_sub, hfactor, mul_one]
      _ = r * ‖root w - 1‖ := by rw [norm_mul, hnorm]
      _ < ε / 3 := by simpa [mul_comm] using (lt_div_iff₀ hr₀).mp hdist
  refine lt_of_le_of_lt (Metric.ediam_le ?_) ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith : 2 * (ε / 3) < ε))
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hxy := dist_triangle_right x y (center x)
  have hy' := radius hy
  rw [← same hx hy] at hy'
  linarith [radius hx]
