import OMAStatements.S_mo_458330
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

open OMA.S_mo_458330 MeasureTheory Set Filter
open scoped ENNReal Interval Topology

private theorem energy_ac_on_interval {e : ℝ → ℝ}
    (he : AbsolutelyContinuousOnHalfLine e) {b : ℝ} (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval e 0 b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := he ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, I⟩ ⟨hend, hdisj⟩ hlen
  exact h n I (fun i hi ↦ by
    obtain ⟨ha, hb'⟩ := hend i hi
    rw [uIcc_of_le hb] at ha hb'
    exact ⟨ha.1, hb'.1⟩) hdisj hlen

private theorem energy_pairing_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x ^ 2 ∂μ) - 2 * (∫ x, a x * a x ∂μ) ≤
      (∫ x, b x ^ 2 ∂μ) - 2 * (∫ x, a x * b x ∂μ) := by
  have hab : Integrable (fun x ↦ a x * b x) μ := ha.integrable_mul hb
  have ha2 : Integrable (fun x ↦ a x ^ 2) μ := by
    simpa only [pow_two, Pi.mul_def] using ha.integrable_mul ha
  have hb2 : Integrable (fun x ↦ b x ^ 2) μ := by
    simpa only [pow_two, Pi.mul_def] using hb.integrable_mul hb
  have hs : 0 ≤ ∫ x, (b x - a x) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hs' : (∫ x, (b x - a x) ^ 2 ∂μ) =
      (∫ x, b x ^ 2 ∂μ) - 2 * (∫ x, a x * b x ∂μ) + (∫ x, a x ^ 2 ∂μ) := by
    calc
      _ = ∫ x, (b x ^ 2 - 2 * (a x * b x)) + a x ^ 2 ∂μ := by
        congr 1
        funext x
        ring
      _ = _ := by
        have hadd := integral_add (hb2.sub (hab.const_mul 2)) ha2
        simp only [Pi.sub_apply] at hadd
        rw [hadd, integral_sub hb2 (hab.const_mul 2), integral_const_mul]
  have hpow : (fun x ↦ a x ^ 2) = (fun x ↦ a x * a x) := by simp only [pow_two]
  rw [← hpow]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_458330.main := by
  intro p p' q q' hp hp' _ hpconj _ hq' _
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)⟩
  let _ : Fact (1 ≤ ENNReal.ofReal p') :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hp'.le⟩
  intro f w u v hfw hfu _ _ hv hwk hf2 hac
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
    (Real.holderConjugate_iff.mpr ⟨by linarith, hpconj⟩).ennrealOfReal
  obtain ⟨c, hc⟩ := hwk
  let z (t : ℝ) : SpatialLp p' := c + ∫ s in 0..t, v s
  have hfz : ∀ᵐ t ∂timeMeasure, f t =ᵐ[volume] z t := by
    filter_upwards [hfu, hc] with t ht hct
    exact ht.trans (by rw [show u t = z t from hct])
  have hvloc : LocallyIntegrable v timeMeasure :=
    hv.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq'.le)
  have hvcompact (n : ℕ) : IntegrableOn v (Icc 0 (n : ℝ)) volume := by
    have h := hvloc.integrableOn_isCompact (k := Icc 0 (n : ℝ)) isCompact_Icc
    simpa only [IntegrableOn, timeMeasure, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self] using h
  have hpos : ∀ᵐ t ∂timeMeasure, 0 < t := by
    have h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    exact ae_restrict_of_ae_eq_of_ae_restrict Ioi_ae_eq_Ici h
  suffices hlocal : ∀ n : ℕ, ∀ᵐ t ∂timeMeasure, t ∈ Ioo 0 (n : ℝ) →
      HasDerivAt (energy f) (2 * ∫ x, f t x * v t x) t by
    filter_upwards [ae_all_iff.mpr hlocal, hpos] with t ht htpos
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ht n ⟨htpos, hn⟩
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have heac := energy_ac_on_interval hac hn
  have hvint : IntervalIntegrable v volume 0 (n : ℝ) := by
    rw [intervalIntegrable_iff, uIoc_of_le hn]
    exact (hvcompact n).mono_set Ioc_subset_Icc_self
  have hzc : ContinuousOn z (Ioo 0 (n : ℝ)) := by
    apply continuousOn_const.add
    apply (intervalIntegral.continuousOn_primitive_interval' hvint left_mem_uIcc).mono
    rw [uIcc_of_le hn]
    exact Ioo_subset_Icc_self
  have hec : ContinuousOn (energy f) (Ioo 0 (n : ℝ)) := by
    apply heac.continuousOn.mono
    rw [uIcc_of_le hn]
    exact Ioo_subset_Icc_self
  filter_upwards [hfw, hfz, ae_restrict_of_ae heac.ae_differentiableAt,
    ae_restrict_of_ae hvint.ae_hasDerivAt_integral] with t hwt hzt het hdt
  intro ht
  have htcc : t ∈ uIcc 0 (n : ℝ) := by
    rw [uIcc_of_le hn]
    exact Ioo_subset_Icc_self ht
  have hzero : (0 : ℝ) ∈ uIcc 0 (n : ℝ) := left_mem_uIcc
  have hzderiv : HasDerivAt z (v t) t := (hdt htcc 0 hzero).const_add c
  let pairing : SpatialLp p' →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (ENNReal.ofReal p) (ENNReal.ofReal p') (w t)
  have pairing_integral (a : SpatialLp p') {b : SpaceCircle → ℝ}
      (hb : b =ᵐ[volume] a) : pairing a = ∫ x, f t x * b x := by
    dsimp only [pairing]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hwt, hb] with x hw hb'
    simp [hw, hb']
  -- Subtract the supporting linear functional of the squared norm at time t.
  let gap (r : ℝ) : ℝ := energy f r - 2 * pairing (z r)
  have hgap : ContinuousOn gap (Ioo 0 (n : ℝ)) :=
    hec.sub (continuousOn_const.mul (pairing.continuous.comp_continuousOn hzc))
  have hgap_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 (n : ℝ)), gap t ≤ gap r := by
    have hsub : Ioo 0 (n : ℝ) ⊆ Ici (0 : ℝ) := fun _ hr ↦ hr.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfz,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (isOpen_Ioo.measurableSet)] with r hr hrpos
    change energy f t - 2 * pairing (z t) ≤ energy f r - 2 * pairing (z r)
    rw [pairing_integral (z t) hzt, pairing_integral (z r) hr]
    exact energy_pairing_bound (hf2 t ht.1.le) (hf2 r hrpos.1.le)
  -- Continuity extends the almost-everywhere bound to the whole open interval.
  have hgap_le : EqOn (fun r ↦ max (gap t) (gap r)) gap (Ioo 0 (n : ℝ)) :=
    Measure.eqOn_open_of_ae_eq (hgap_ae.mono fun _ hr ↦ max_eq_right hr) isOpen_Ioo
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk hgap)) hgap
  have hmin : IsLocalMin gap t :=
    Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦
      max_eq_right_iff.mp (hgap_le hr)
  have hpair_deriv : HasDerivAt (fun r ↦ pairing (z r)) (pairing (v t)) t :=
    pairing.hasFDerivAt.comp_hasDerivAt t hzderiv
  have hgap_deriv := (het htcc).hasDerivAt.sub (hpair_deriv.const_mul 2)
  have heq : deriv (energy f) t - 2 * pairing (v t) = 0 :=
    hmin.hasDerivAt_eq_zero hgap_deriv
  rw [pairing_integral (v t) Filter.EventuallyEq.rfl] at heq
  simpa only [sub_eq_zero.mp heq] using (het htcc).hasDerivAt
