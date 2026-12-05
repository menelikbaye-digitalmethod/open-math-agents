import OMAStatements.S_mo_314156
import Mathlib

namespace OMA.S_mo_314156

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

private noncomputable def layerMeasure : Measure ℝ := volume.restrict (Ici 0)

private instance : SigmaFinite layerMeasure := by
  unfold layerMeasure
  infer_instance

private def level (t : ℝ) : Set ℝ≥0 := {x | t < (x : ℝ)}

private lemma measurableSet_level (t : ℝ) : MeasurableSet (level t) :=
  measurableSet_lt measurable_const measurable_coe_nnreal_real

private lemma layerMeasure_Iio (r : ℝ) :
    layerMeasure (Iio r) = ENNReal.ofReal r := by
  rw [layerMeasure, Measure.restrict_apply measurableSet_Iio]
  have he : Iio r ∩ Ici 0 = Ico 0 r := by ext t; simp [and_comm]
  rw [he, Real.volume_Ico, sub_zero]

variable {π : Measure ℝ≥0} [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
private lemma integrable_moment (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) :
    Integrable (fun x : ℝ≥0 => (x : ℝ)) π := by
  simpa using integrable_toReal_of_lintegral_ne_top
    (f := fun x : ℝ≥0 => (x : ℝ≥0∞)) (by fun_prop) hm.ne

private lemma integral_layer (r c : ℝ) (hr : 0 ≤ r) :
    (∫ t, (Iio r).indicator (fun _ => c) t ∂layerMeasure) = r * c := by
  rw [integral_indicator_const _ measurableSet_Iio, Measure.real, layerMeasure_Iio,
    ENNReal.toReal_ofReal hr, smul_eq_mul]

private noncomputable def layerIntegral (π : Measure ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  ∫ x in level t, f x ∂π

private lemma layer_identity (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞)
    (f : ℝ≥0 → ℝ) (hf : MemLp f 2 π) :
    Integrable (fun t => layerIntegral π f t ^ 2) layerMeasure ∧
    (∫ x, f x * (∫ y, min (x : ℝ) (y : ℝ) * f y ∂π) ∂π) =
      ∫ t, layerIntegral π f t ^ 2 ∂layerMeasure := by
  let K (z : ℝ≥0 × ℝ≥0) := f z.1 * f z.2
  let R (z : ℝ≥0 × ℝ≥0) := min (z.1 : ℝ) (z.2 : ℝ)
  let H (z : ℝ≥0 × ℝ≥0) (t : ℝ) := (Iio (R z)).indicator (fun _ => K z) t
  have hR : Measurable R := (measurable_coe_nnreal_real.comp measurable_fst).min
    (measurable_coe_nnreal_real.comp measurable_snd)
  have hR0 (z : ℝ≥0 × ℝ≥0) : 0 ≤ R z := le_min (by positivity) (by positivity)
  have hK : AEMeasurable K (π.prod π) :=
    hf.1.aemeasurable.comp_fst.mul hf.1.aemeasurable.comp_snd
  have hHS : MeasurableSet {w : (ℝ≥0 × ℝ≥0) × ℝ | w.2 < R w.1} :=
    measurableSet_lt measurable_snd (hR.comp measurable_fst)
  have hH : AEStronglyMeasurable (Function.uncurry H) ((π.prod π).prod layerMeasure) := by
    change AEStronglyMeasurable
      (({w : (ℝ≥0 × ℝ≥0) × ℝ | w.2 < R w.1} : Set _).indicator (K ∘ Prod.fst)) _
    exact hK.comp_fst.aestronglyMeasurable.indicator hHS
  have hsquare : Integrable (fun x => f x ^ 2) π := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hf.integrable_norm_pow (p := 2) (by decide))
  have hx := integrable_moment hm
  have hdom : Integrable (fun z : ℝ≥0 × ℝ≥0 =>
      ((z.1 : ℝ) * f z.2 ^ 2 + f z.1 ^ 2 * (z.2 : ℝ)) / 2) (π.prod π) :=
    ((hx.mul_prod hsquare).add (hsquare.mul_prod hx)).div_const 2
  have hB : Integrable (fun z => R z * |K z|) (π.prod π) := by
    refine hdom.mono' (hR.aemeasurable.mul hK.abs).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hR0 z) (abs_nonneg _))]
    change R z * |f z.1 * f z.2| ≤ _
    rw [abs_mul]
    have hab : |f z.1| * |f z.2| ≤ (f z.1 ^ 2 + f z.2 ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|f z.1| - |f z.2|), sq_abs (f z.1), sq_abs (f z.2)]
    calc
      _ ≤ R z * ((f z.1 ^ 2 + f z.2 ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (hR0 z)
      _ = (R z * f z.2 ^ 2 + f z.1 ^ 2 * R z) / 2 := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
  have hHi : Integrable (Function.uncurry H) ((π.prod π).prod layerMeasure) := by
    refine (integrable_prod_iff hH).mpr ⟨ae_of_all _ (fun z => ?_), ?_⟩
    · change Integrable ((Iio (R z)).indicator (fun _ => K z)) layerMeasure
      have hi : IntegrableOn (fun _ => K z) (Iio (R z)) layerMeasure :=
        integrableOn_const (hs := (layerMeasure_Iio (R z)).trans_ne ENNReal.ofReal_ne_top)
      exact hi.integrable_indicator measurableSet_Iio
    · have he (z : ℝ≥0 × ℝ≥0) : (∫ t, ‖H z t‖ ∂layerMeasure) = R z * |K z| := by
        simp_rw [H, norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
        exact integral_layer _ _ (hR0 z)
      change Integrable (fun z => ∫ t, ‖H z t‖ ∂layerMeasure) (π.prod π)
      simpa only [he] using hB
  have hKint : Integrable (fun z => R z * K z) (π.prod π) := by
    have he (z : ℝ≥0 × ℝ≥0) : (∫ t, H z t ∂layerMeasure) = R z * K z :=
      integral_layer _ _ (hR0 z)
    have hi := hHi.integral_prod_left
    change Integrable (fun z => ∫ t, H z t ∂layerMeasure) (π.prod π) at hi
    simpa only [he] using hi
  have hcross (t : ℝ) :
      (∫ z, H z t ∂π.prod π) = layerIntegral π f t ^ 2 := by
    have he (z : ℝ≥0 × ℝ≥0) : H z t =
        (level t).indicator f z.1 * (level t).indicator f z.2 := by
      by_cases h₁ : t < (z.1 : ℝ) <;> by_cases h₂ : t < (z.2 : ℝ) <;>
        simp [H, R, K, level, h₁, h₂]
    simp_rw [he, integral_prod_mul, integral_indicator (measurableSet_level t), layerIntegral, pow_two]
  refine ⟨?_, ?_⟩
  · have hi := hHi.integral_prod_right
    change Integrable (fun t => ∫ z, H z t ∂π.prod π) layerMeasure at hi
    simpa only [hcross] using hi
  · calc
      _ = ∫ x, ∫ y, R (x, y) * K (x, y) ∂π ∂π := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change f x * (∫ y, min (x : ℝ) (y : ℝ) * f y ∂π) =
            ∫ y, R (x, y) * K (x, y) ∂π
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun y => by dsimp [R, K]; ring
      _ = ∫ z, R z * K z ∂π.prod π := integral_integral hKint
      _ = ∫ z, ∫ t, H z t ∂layerMeasure ∂π.prod π := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => (integral_layer _ _ (hR0 z)).symm
      _ = ∫ t, ∫ z, H z t ∂π.prod π ∂layerMeasure := integral_integral_swap hHi
      _ = _ := integral_congr_ae (ae_of_all _ hcross)


omit [IsProbabilityMeasure π] in
private lemma lintegral_levels [SFinite π] :
    (∫⁻ t, π (level t) ∂layerMeasure) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
  let W (t : ℝ) (x : ℝ≥0) := (level t).indicator (fun _ => (1 : ℝ≥0∞)) x
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (({z : ℝ × ℝ≥0 | z.1 < (z.2 : ℝ)} : Set _).indicator (fun _ => 1))
    apply measurable_const.indicator
    exact measurableSet_lt measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)
  have ht (t : ℝ) : (∫⁻ x, W t x ∂π) = π (level t) := by
    change (∫⁻ x, (level t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂π) = _
    rw [lintegral_indicator_const (measurableSet_level t), one_mul]
  have hx (x : ℝ≥0) : (∫⁻ t, W t x ∂layerMeasure) = (x : ℝ≥0∞) := by
    have he (t : ℝ) : W t x = (Iio (x : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      by_cases ht : t < (x : ℝ) <;> simp [W, level, ht]
    simp_rw [he, lintegral_indicator_const measurableSet_Iio, one_mul, layerMeasure_Iio]
    simp
  simp_rw [← ht]
  rw [lintegral_lintegral_swap hW.aemeasurable]
  simp_rw [hx]

private lemma basis_countable {ι : Type} (b : HilbertBasis ι ℝ (Lp ℝ 2 π)) : Countable ι := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hsep : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1 / 2 : ℝ)) (Metric.ball (b j) (1 / 2 : ℝ))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hiz hjz => ?_
    have hdist : 1 ≤ dist (b i) (b j) := by
      rw [dist_eq_norm]
      have h := norm_sub_sq_real (b i) (b j)
      rw [b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        b.orthonormal.inner_eq_zero hij] at h
      by_contra! hlt
      nlinarith [norm_nonneg (b i - b j), mul_nonneg (norm_nonneg (b i - b j)) (sub_nonneg.mpr hlt.le)]
    have hi := Metric.mem_ball.mp hiz
    have hj := Metric.mem_ball.mp hjz
    rw [dist_comm z (b i)] at hi
    linarith [dist_triangle (b i) z (b j)]
  exact hsep.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))

private lemma parseval_level {ι : Type} (b : HilbertBasis ι ℝ (Lp ℝ 2 π)) (t : ℝ) :
    (∑' i, ENNReal.ofReal (layerIntegral π (b i) t ^ 2)) = π (level t) := by
  let hfin : π (level t) ≠ ∞ := measure_ne_top π _
  let v := indicatorConstLp 2 (measurableSet_level t) hfin (1 : ℝ)
  have hin (i : ι) : ⟪v, b i⟫ = layerIntegral π (b i) t :=
    L2.inner_indicatorConstLp_one (measurableSet_level t) hfin (b i)
  have hs := b.hasSum_inner_mul_inner v v
  have hn : ⟪v, v⟫ = (π (level t)).toReal := by
    simpa [v, Measure.real] using
      (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_level t)
        (measurableSet_level t) hfin hfin)
  have hpair (i : ι) : ⟪v, b i⟫ * ⟪b i, v⟫ = layerIntegral π (b i) t ^ 2 := by
    rw [real_inner_comm v (b i), hin, pow_two]
  have hsum : HasSum (fun i => layerIntegral π (b i) t ^ 2) (π (level t)).toReal := by
    simpa only [hpair, hn] using hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_toReal hfin]

private lemma trace_identity {ι : Type} (b : HilbertBasis ι ℝ (Lp ℝ 2 π))
    (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) :
    HasSum (fun i => kernelDiagonal π (b i)) (∫ x, (x : ℝ) ∂π) := by
  let countable := basis_countable b
  have hi (i : ι) := layer_identity hm (b i) (Lp.memLp (b i))
  have hnonneg (i : ι) : 0 ≤ kernelDiagonal π (b i) := by
    rw [kernelDiagonal, (hi i).2]
    exact integral_nonneg (fun _ => sq_nonneg _)
  let T (i : ι) := ENNReal.ofReal (kernelDiagonal π (b i))
  have hT (i : ι) : T i = ∫⁻ t, ENNReal.ofReal (layerIntegral π (b i) t ^ 2) ∂layerMeasure := by
    dsimp [T]
    rw [kernelDiagonal, (hi i).2]
    exact ofReal_integral_eq_lintegral_ofReal (hi i).1 (ae_of_all _ (fun _ => sq_nonneg _))
  have hs : (∑' i, T i) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
    simp_rw [hT]
    rw [← lintegral_tsum (fun i => (hi i).1.aemeasurable.ennreal_ofReal)]
    simp_rw [parseval_level b, lintegral_levels]
  have hsumm := ENNReal.summable_toReal (f := T) (hs ▸ hm.ne)
  have hreal (i : ι) : (T i).toReal = kernelDiagonal π (b i) := ENNReal.toReal_ofReal (hnonneg i)
  have htot := ENNReal.tsum_toReal_eq (f := T) (fun _ => ENNReal.ofReal_ne_top)
  simp_rw [hs, hreal] at htot
  have hmreal : (∫ x, (x : ℝ) ∂π) = (∫⁻ x, (x : ℝ≥0∞) ∂π).toReal := by
    simpa using (integral_toReal (f := fun x : ℝ≥0 => (x : ℝ≥0∞))
      (by fun_prop) (ae_of_all _ (fun _ => ENNReal.coe_lt_top)))
  rw [hmreal, htot]
  exact (show Summable (fun i => kernelDiagonal π (b i)) from by simpa only [hreal] using hsumm).hasSum

end OMA.S_mo_314156

theorem OMA.solution : type_of% @OMA.S_mo_314156.main := by
  intro π _ hm ι b
  exact OMA.S_mo_314156.trace_identity b hm
