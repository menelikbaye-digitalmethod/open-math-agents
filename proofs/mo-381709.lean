import OMAStatements.S_mo_381709
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_381709

open OMA.S_mo_381709

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : ℝ → ℝ} {u : α → ℝ}

private theorem modular_comparison (hzero : φ 0 = 0) (hmono : MonotoneOn φ (Ici 0))
    (hu : Measurable u) {scale : ℝ} (hscale : 0 < scale) :
    sequenceModular μ φ u scale ≤ modular μ φ u scale ∧
      modular μ φ u (2 * scale) ≤ sequenceModular μ φ u scale := by
  let term (n : ℤ) : α → ℝ≥0∞ :=
    (band u n).indicator fun _ => ENNReal.ofReal (φ ((2 : ℝ) ^ n / scale))
  have hband (n : ℤ) : MeasurableSet (band u n) :=
    (measurableSet_le measurable_const hu.abs).inter
      (measurableSet_lt hu.abs measurable_const)
  have hsum : sequenceModular μ φ u scale = ∫⁻ x, ∑' n, term n x ∂μ := by
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hband n)).aemeasurable)]
    exact tsum_congr fun n => (lintegral_indicator_const (hband n) _).symm
  have hpoint (x : α) :
      (∑' n, term n x) ≤ ENNReal.ofReal (φ (|u x| / scale)) ∧
        ENNReal.ofReal (φ (|u x| / (2 * scale))) ≤ (∑' n, term n x) := by
    by_cases hx : |u x| = 0
    · have hnot (n : ℤ) : x ∉ band u n := by
        intro hn
        have hpos : 0 < (2 : ℝ) ^ n := by positivity
        have hle : (2 : ℝ) ^ n ≤ |u x| := hn.1
        linarith
      simp [term, hnot, hx, hzero]
    · obtain ⟨n, hn⟩ :=
        exists_mem_Ico_zpow (lt_of_le_of_ne (abs_nonneg (u x)) (fun h => hx h.symm))
          (show (1 : ℝ) < 2 by norm_num)
      have hstrict : StrictMono (fun k : ℤ => (2 : ℝ) ^ k) :=
        zpow_right_strictMono₀ (by norm_num)
      have hother (m : ℤ) (hm : m ≠ n) : term m x = 0 := by
        apply indicator_of_notMem
        intro hmx
        change (2 : ℝ) ^ m ≤ |u x| ∧ |u x| < (2 : ℝ) ^ (m + 1) at hmx
        rcases lt_or_gt_of_ne hm with hmn | hnm
        · exact (not_lt_of_ge (hstrict.monotone (show m + 1 ≤ n by omega) |>.trans
            hn.1)) hmx.2
        · exact (not_lt_of_ge (hstrict.monotone (show n + 1 ≤ m by omega) |>.trans
            hmx.1)) hn.2
      rw [tsum_eq_single n hother, show term n x = ENNReal.ofReal
        (φ ((2 : ℝ) ^ n / scale)) from indicator_of_mem (show x ∈ band u n from hn) _]
      constructor
      · exact ENNReal.ofReal_le_ofReal
          (hmono (by change 0 ≤ (2 : ℝ) ^ n / scale; positivity)
            (by change 0 ≤ |u x| / scale; positivity) (div_le_div_of_nonneg_right hn.1 hscale.le))
      · apply ENNReal.ofReal_le_ofReal
        apply hmono (by change 0 ≤ |u x| / (2 * scale); positivity)
          (by change 0 ≤ (2 : ℝ) ^ n / scale; positivity)
        have hup : |u x| < (2 : ℝ) ^ n * 2 := by
          simpa only [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] using hn.2
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * scale) hscale]
        exact le_of_lt (by nlinarith [mul_lt_mul_of_pos_right hup hscale])
  rw [hsum]
  exact ⟨lintegral_mono (fun x => (hpoint x).1), lintegral_mono (fun x => (hpoint x).2)⟩

private theorem admissible_scale (hzero : φ 0 = 0) (hconv : ConvexOn ℝ (Ici 0) φ)
    (hfinite : ∃ scale > 0, modular μ φ u scale < ∞) :
    {scale : ℝ | 0 < scale ∧ modular μ φ u scale ≤ 1}.Nonempty := by
  obtain ⟨scale, hscale, hfin⟩ := hfinite
  let s : ℝ := max 1 (modular μ φ u scale).toReal
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have hsi1 : s⁻¹ ≤ 1 := (inv_le_one₀ hs).mpr hs1
  have hcontract (t : ℝ) (ht : 0 ≤ t) : φ (s⁻¹ * t) ≤ s⁻¹ * φ t := by
    have h := hconv.2 (show t ∈ Ici 0 from ht) (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      hsi (sub_nonneg.mpr hsi1) (by ring : s⁻¹ + (1 - s⁻¹) = 1)
    simpa [smul_eq_mul, hzero] using h
  refine ⟨s * scale, mul_pos hs hscale, ?_⟩
  change modular μ φ u (s * scale) ≤ 1
  calc
    modular μ φ u (s * scale) ≤
        ∫⁻ x, ENNReal.ofReal s⁻¹ * ENNReal.ofReal (φ (|u x| / scale)) ∂μ := by
      refine lintegral_mono fun x => ?_
      have harg : |u x| / (s * scale) = s⁻¹ * (|u x| / scale) := by ring
      rw [← ENNReal.ofReal_mul hsi, harg]
      exact ENNReal.ofReal_le_ofReal (hcontract _ (by positivity))
    _ = ENNReal.ofReal s⁻¹ * modular μ φ u scale :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal s := by
      apply mul_le_mul_right
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    _ = 1 := by rw [← ENNReal.ofReal_mul hsi, inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]

private theorem gauge_comparison (hzero : φ 0 = 0) (hmono : MonotoneOn φ (Ici 0))
    (hconv : ConvexOn ℝ (Ici 0) φ) (hu : Measurable u)
    (hfinite : ∃ scale > 0, modular μ φ u scale < ∞) :
    gauge (modular μ φ u) / 2 ≤ gauge (sequenceModular μ φ u) ∧
      gauge (sequenceModular μ φ u) ≤ gauge (modular μ φ u) := by
  let integralScales : Set ℝ := {scale | 0 < scale ∧ modular μ φ u scale ≤ 1}
  let sequenceScales : Set ℝ := {scale | 0 < scale ∧ sequenceModular μ φ u scale ≤ 1}
  have hintegral : integralScales.Nonempty := admissible_scale hzero hconv hfinite
  have hsubset : integralScales ⊆ sequenceScales := by
    intro scale hscale
    exact ⟨hscale.1, (modular_comparison hzero hmono hu hscale.1).1.trans hscale.2⟩
  have hsequence : sequenceScales.Nonempty := hintegral.mono hsubset
  have hboundedIntegral : BddBelow integralScales := ⟨0, fun _ h => h.1.le⟩
  have hboundedSequence : BddBelow sequenceScales := ⟨0, fun _ h => h.1.le⟩
  change sInf integralScales / 2 ≤ sInf sequenceScales ∧
    sInf sequenceScales ≤ sInf integralScales
  constructor
  · refine le_csInf hsequence fun scale hscale => ?_
    have hscale : 2 * scale ∈ integralScales :=
      ⟨mul_pos (by norm_num) hscale.1, (modular_comparison hzero hmono hu hscale.1).2.trans hscale.2⟩
    have hbound := csInf_le hboundedIntegral hscale
    linarith
  · exact le_csInf hintegral fun scale hscale => csInf_le hboundedSequence (hsubset hscale)

end OMA.P_mo_381709

theorem OMA.solution : type_of% @OMA.S_mo_381709.main := by
  intro d φ u hzero _ hmono hconv _ _ _ _ hu hfinite
  exact OMA.P_mo_381709.gauge_comparison hzero hmono hconv hu hfinite
