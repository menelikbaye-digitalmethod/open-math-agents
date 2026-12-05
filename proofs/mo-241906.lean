import OMAStatements.S_mo_241906
import Mathlib

open MeasureTheory Filter Topology ENNReal ProbabilityTheory OMA.S_mo_241906

namespace OMAsol

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def Lf : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

lemma Lf_apply (x : E2) : Lf x = x 0 + x 1 := by simp [Lf]

def Aset : Set E2 := Lf ⁻¹' Set.Ici 0

lemma map_eq : ∃ v : NNReal, v ≠ 0 ∧ (stdGaussian E2).map Lf = gaussianReal 0 v := by
  have h1 : (stdGaussian E2).map Lf
      = gaussianReal (∫ x, Lf x ∂(stdGaussian E2)) (variance Lf (stdGaussian E2)).toNNReal := by
    first
    | exact IsGaussian.map_eq_gaussianReal Lf
    | exact IsGaussian.map_eq_gaussianReal (μ := stdGaussian E2) Lf
  have hm : ∫ x, Lf x ∂(stdGaussian E2) = 0 := by
    first
    | exact integral_strongDual_stdGaussian Lf
    | exact integral_dual_stdGaussian Lf
    | simp
  have hv : variance Lf (stdGaussian E2) = ‖Lf‖ ^ 2 := by
    first
    | exact variance_dual_stdGaussian Lf
    | exact variance_strongDual_stdGaussian Lf
    | simp
  have hne : Lf ≠ 0 := by
    intro h
    have := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    simp [Lf_apply] at this
  refine ⟨(variance Lf (stdGaussian E2)).toNNReal, ?_, by rw [h1, hm]⟩
  rw [hv]
  intro h0
  rw [Real.toNNReal_eq_zero] at h0
  have := pow_pos (norm_pos_iff.mpr hne) 2
  linarith

lemma lp1 (x y : E2) : lpDist 1 x y = |x 0 - y 0| + |x 1 - y 1| := by
  unfold lpDist
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
  simp [Fin.sum_univ_two]

lemma lpInf (x y : E2) : lpDist ⊤ x y = max |x 0 - y 0| |x 1 - y 1| := by
  unfold lpDist
  rw [PiLp.norm_eq_ciSup]
  apply le_antisymm
  · apply ciSup_le; intro i; fin_cases i <;> simp
  · apply max_le
    · refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) 0); simp
    · refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) 1); simp

lemma set1 (ε : ℝ) : lpNbhd 1 Aset ε \ Aset = Lf ⁻¹' Set.Ico (-ε) 0 := by
  ext y
  simp only [lpNbhd, Aset, Set.mem_diff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ico,
    Set.mem_Ici, Lf_apply, lp1, not_le]
  constructor
  · rintro ⟨⟨x, hx, hd⟩, hy⟩
    exact ⟨by linarith [le_abs_self (x 0 - y 0), le_abs_self (x 1 - y 1)], hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨WithLp.toLp 2 ![-y 1, y 1], by simp, ?_⟩, h2⟩
    have e : |-y 1 - y 0| = -(y 0 + y 1) := by rw [abs_of_pos (by linarith)]; ring
    simp [e]
    try linarith

lemma setInf (ε : ℝ) : lpNbhd ⊤ Aset ε \ Aset = Lf ⁻¹' Set.Ico (-(2 * ε)) 0 := by
  ext y
  simp only [lpNbhd, Aset, Set.mem_diff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ico,
    Set.mem_Ici, Lf_apply, lpInf, not_le, max_le_iff]
  constructor
  · rintro ⟨⟨x, hx, hd1, hd2⟩, hy⟩
    exact ⟨by linarith [le_abs_self (x 0 - y 0), le_abs_self (x 1 - y 1)], hy⟩
  · rintro ⟨h1, h2⟩
    set d := -(y 0 + y 1) / 2 with hd
    have hdp : 0 < d := by rw [hd]; linarith
    have e : ∀ a : ℝ, |a + d - a| = d := fun a => by rw [add_sub_cancel_left, abs_of_pos hdp]
    refine ⟨⟨WithLp.toLp 2 ![y 0 + d, y 1 + d], ?_, ?_, ?_⟩, h2⟩
    · simp
      try (rw [hd]; linarith)
    · simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [e]; rw [hd]; linarith
    · simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [e]; rw [hd]; linarith

lemma hbounds (v : NNReal) (hv : v ≠ 0) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-1 / (2 * v))) * ENNReal.ofReal t
        ≤ gaussianReal 0 v (Set.Ico (-t) 0) ∧
      gaussianReal 0 v (Set.Ico (-t) 0) ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) * ENNReal.ofReal t := by
  have hvpos : (0:ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v : 0 < 2 * (v:ℝ) := by positivity
  rw [gaussianReal_apply 0 hv]
  have hvol : volume (Set.Ico (-t) 0) = ENNReal.ofReal t := by
    rw [Real.volume_Ico, zero_sub, neg_neg]
  constructor
  · rw [← hvol, ← setLIntegral_const]
    have key : ∀ x ∈ Set.Ico (-t) 0, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-1 / (2 * v)))
        ≤ gaussianPDF 0 v x := by
      intro x hx
      unfold gaussianPDF gaussianPDFReal
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have : (x - 0) ^ 2 ≤ 1 := by obtain ⟨h1, h2⟩ := hx; nlinarith
      rw [div_le_div_iff₀ h2v h2v]
      nlinarith [mul_le_mul_of_nonneg_right this h2v.le]
    first
    | exact setLIntegral_mono' measurableSet_Ico key
    | exact setLIntegral_mono (measurable_gaussianPDF 0 v) key
  · rw [← hvol, ← setLIntegral_const]
    have key : ∀ x ∈ Set.Ico (-t) 0, gaussianPDF 0 v x
        ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
      intro x _
      unfold gaussianPDF gaussianPDFReal
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_of_le_one_right (by positivity)
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ (x - 0) ^ 2 / (2 * v) := by positivity
      rw [neg_div]; linarith
    first
    | exact setLIntegral_mono' measurableSet_Ico key
    | exact setLIntegral_mono measurable_const key

end OMAsol

open OMAsol in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241906.main) := by
  intro H
  obtain ⟨v, hv, hmap⟩ := map_eq
  have convA : Convex ℝ Aset := (convex_Ici (0:ℝ)).linear_preimage Lf.toLinearMap
  have closedA : IsClosed Aset := isClosed_Ici.preimage Lf.continuous
  have intA : (interior Aset).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 1], mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_Ioi.preimage Lf.continuous).mem_nhds ?_)
        (fun w hw => le_of_lt hw))⟩
    show (0:ℝ) < Lf _
    rw [Lf_apply]; simp
    try norm_num
  have H1 := H 2 (by norm_num) 1 le_rfl Aset convA closedA intA
  have H2 := H 2 (by norm_num) ⊤ le_top Aset convA closedA intA
  set I := (∫⁻ x in frontier Aset, ENNReal.ofReal (gaussDensity 2 x) ∂surfaceMeasure 2) with hI
  set h : ℝ → ℝ≥0∞ := fun t => gaussianReal 0 v (Set.Ico (-t) 0) with hh
  have hγ : ∀ t, stdGaussian E2 (Lf ⁻¹' Set.Ico (-t) 0) = h t := by
    intro t; show _ = gaussianReal 0 v (Set.Ico (-t) 0)
    rw [← hmap, Measure.map_apply Lf.continuous.measurable measurableSet_Ico]
  have H1' : Tendsto (fun ε => h ε / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 I) := by
    refine H1.congr' (Eventually.of_forall fun ε => ?_)
    simp only [set1, hγ]
  have H2' : Tendsto (fun ε => h (2 * ε) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 I) := by
    refine H2.congr' (Eventually.of_forall fun ε => ?_)
    simp only [setInf, hγ]
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with ε h1 h2
    exact ⟨h1, h2⟩
  set c1 := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-1 / (2 * v)) with hc1
  set c2 := (Real.sqrt (2 * Real.pi * v))⁻¹ with hc2
  have hvpos : (0:ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc1p : 0 < c1 := by rw [hc1]; positivity
  have lo : ENNReal.ofReal c1 ≤ I := by
    refine ge_of_tendsto H1' (ev.mono fun ε hε => ?_)
    have hb := (hbounds v hv ε hε.1 hε.2.le).1
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hε.1)) (Or.inl ofReal_ne_top)]
    exact hb
  have up : I ≤ ENNReal.ofReal c2 := by
    refine le_of_tendsto H1' (ev.mono fun ε hε => ?_)
    have hb := (hbounds v hv ε hε.1 hε.2.le).2
    exact ENNReal.div_le_of_le_mul hb
  have hI0 : I ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc1p) lo)
  have hItop : I ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top up
  have t2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ioi] at hε ⊢; linarith
  have H3 := ENNReal.Tendsto.const_mul (H1'.comp t2) (Or.inl hI0) (a := 2)
  have H5 : Tendsto (fun ε => h (2 * ε) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (2 * I)) := by
    refine H3.congr' (ev.mono fun ε hε => ?_)
    simp only [Function.comp]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ two_ne_zero ofNat_ne_top]
  have e := tendsto_nhds_unique H2' H5
  have := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul] at this
  have hp := ENNReal.toReal_pos hI0 hItop
  have h2 : (2:ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at this
  linarith
