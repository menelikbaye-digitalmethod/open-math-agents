import OMAReductions.R_mo_219860_R1

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

open OMA.S_mo_219860 (Plane)
open OMA.R_mo_219860_R1 (continuous_disk_area)

namespace OMA.P_mo_219860_R1_H2

private lemma preimage_add_closedBall (x : Plane) (r : ℝ) :
    (fun v : Plane => x + v) ⁻¹' closedBall x r = closedBall 0 r := by
  ext v
  simp [mem_closedBall, dist_eq_norm]

private lemma volume_closedBall_eq_zero (x : Plane) (r : ℝ) :
    volume (closedBall x r) = volume (closedBall (0 : Plane) r) := by
  rw [← preimage_add_closedBall x r, measure_preimage_add]

private lemma volume_closedBall_pos {r : ℝ} (hr : 0 < r) :
    0 < volume (closedBall (0 : Plane) r) :=
  (Metric.measure_ball_pos volume (0 : Plane) hr).trans_le (measure_mono Metric.ball_subset_closedBall)

private noncomputable def smoothInd (S : Set Plane) (r : ℝ) (x : Plane) : ℝ :=
  (volume (S ∩ closedBall x r)).toReal / (volume (closedBall (0 : Plane) r)).toReal

private lemma smoothInd_mem_Icc (S : Set Plane) {r : ℝ} (hr : 0 < r) (x : Plane) :
    smoothInd S r x ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < (volume (closedBall (0 : Plane) r)).toReal :=
    ENNReal.toReal_pos (volume_closedBall_pos hr).ne' (measure_closedBall_lt_top ..).ne
  have hle : (volume (S ∩ closedBall x r)).toReal ≤ (volume (closedBall (0 : Plane) r)).toReal := by
    rw [← volume_closedBall_eq_zero x r]
    exact ENNReal.toReal_mono (measure_closedBall_lt_top ..).ne (measure_mono inter_subset_right)
  exact ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).mpr hle⟩

private lemma smoothInd_diff_le (S : Set Plane) {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η)
    {x y : Plane} (hxy : dist x y ≤ η) :
    |smoothInd S r x - smoothInd S r y| ≤
      ((volume (closedBall (0 : Plane) (r + η)) - volume (closedBall (0 : Plane) (r - η))).toReal) /
        (volume (closedBall (0 : Plane) r)).toReal := by
  have hpos : 0 < (volume (closedBall (0 : Plane) r)).toReal :=
    ENNReal.toReal_pos (volume_closedBall_pos hr).ne' (measure_closedBall_lt_top ..).ne
  have hsub (a b : Plane) (hab : dist a b ≤ η) :
      S ∩ closedBall a r ⊆ (S ∩ closedBall b r) ∪ (closedBall a (r + η) \ closedBall a (r - η)) := by
    intro z ⟨hzS, hza⟩
    by_cases hzb : z ∈ closedBall b r
    · exact Or.inl ⟨hzS, hzb⟩
    · right
      refine ⟨?_, ?_⟩
      · exact mem_closedBall.mpr ((mem_closedBall.mp hza).trans (by linarith))
      · intro hsmall
        apply hzb
        have h1 : dist z b ≤ dist z a + dist a b := dist_triangle z a b
        have h2 : dist z a ≤ r - η := mem_closedBall.mp hsmall
        exact mem_closedBall.mpr (by linarith)
  have hbound (a b : Plane) (hab : dist a b ≤ η) :
      (volume (S ∩ closedBall a r)).toReal - (volume (S ∩ closedBall b r)).toReal ≤
        (volume (closedBall (0 : Plane) (r + η)) - volume (closedBall (0 : Plane) (r - η))).toReal := by
    have h1 : volume (S ∩ closedBall a r) ≤
        volume (S ∩ closedBall b r) + volume (closedBall a (r + η) \ closedBall a (r - η)) :=
      (measure_mono (hsub a b hab)).trans (measure_union_le _ _)
    have hdiff : volume (closedBall a (r + η) \ closedBall a (r - η)) =
        volume (closedBall (0 : Plane) (r + η)) - volume (closedBall (0 : Plane) (r - η)) := by
      rw [measure_diff (closedBall_subset_closedBall (by linarith))
        isClosed_closedBall.nullMeasurableSet (measure_closedBall_lt_top ..).ne,
        volume_closedBall_eq_zero a (r + η), volume_closedBall_eq_zero a (r - η)]
    rw [hdiff] at h1
    have hfin1 : volume (S ∩ closedBall b r) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top ..).ne
    have hfin2 : volume (closedBall (0 : Plane) (r + η)) -
        volume (closedBall (0 : Plane) (r - η)) ≠ ∞ :=
      ENNReal.sub_ne_top (measure_closedBall_lt_top ..).ne
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
    rw [ENNReal.toReal_add hfin1 hfin2] at htr
    linarith
  have h1 := hbound x y hxy
  have h2 := hbound y x (by rwa [dist_comm])
  rw [smoothInd, smoothInd, ← sub_div, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨h1, h2⟩) hpos.le

private lemma ofReal_abs_ind_sub_smoothInd (S : Set Plane) (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) (x : Plane) :
    ENNReal.ofReal |S.indicator (1 : Plane → ℝ) x - smoothInd S r x| =
      (volume (closedBall (0 : Plane) r))⁻¹ *
        ∫⁻ v in closedBall (0 : Plane) r,
          (S ∆ ((fun z => z + v) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) x := by
  have hBpos : volume (closedBall (0 : Plane) r) ≠ 0 := (volume_closedBall_pos hr).ne'
  have hBfin : volume (closedBall (0 : Plane) r) ≠ ∞ := (measure_closedBall_lt_top ..).ne
  have hmeas_pre : MeasurableSet ((fun v : Plane => x + v) ⁻¹' S) :=
    (continuous_const.add continuous_id).measurable hS
  have hvol_inter : volume (((fun v : Plane => x + v) ⁻¹' S) ∩ closedBall (0 : Plane) r) =
      volume (S ∩ closedBall x r) := by
    have heq : ((fun v : Plane => x + v) ⁻¹' S) ∩ closedBall (0 : Plane) r =
        (fun v : Plane => x + v) ⁻¹' (S ∩ closedBall x r) := by
      ext v
      simp [mem_closedBall, dist_eq_norm]
    rw [heq, measure_preimage_add]
  have hIcc := smoothInd_mem_Icc S hr x
  by_cases hx : x ∈ S
  · have hfn : (fun v : Plane => (S ∆ ((fun z => z + v) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) x) =
        (((fun v : Plane => x + v) ⁻¹' S)ᶜ).indicator (1 : Plane → ℝ≥0∞) := by
      ext v
      by_cases hxv : x + v ∈ S
      · have h1 : x ∉ S ∆ ((fun z => z + v) ⁻¹' S) := by
          simp [Set.mem_symmDiff, hx, hxv]
        have h2 : v ∉ ((fun v : Plane => x + v) ⁻¹' S)ᶜ := by simp [hxv]
        simp [h1, h2]
      · have h1 : x ∈ S ∆ ((fun z => z + v) ⁻¹' S) := by
          simp [Set.mem_symmDiff, hx, hxv]
        have h2 : v ∈ ((fun v : Plane => x + v) ⁻¹' S)ᶜ := by simp [hxv]
        simp [h1, h2]
    rw [hfn, lintegral_indicator hmeas_pre.compl]
    simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hmeas_pre.compl]
    have hcompl : ((fun v : Plane => x + v) ⁻¹' S)ᶜ ∩ closedBall (0 : Plane) r =
        closedBall (0 : Plane) r \ (((fun v : Plane => x + v) ⁻¹' S) ∩ closedBall (0 : Plane) r) := by
      ext v; simp [and_comm]
    rw [hcompl, measure_diff inter_subset_right
      (hmeas_pre.inter isClosed_closedBall.measurableSet).nullMeasurableSet
      (measure_ne_top_of_subset inter_subset_right hBfin), hvol_inter]
    rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (sub_nonneg.mpr hIcc.2)]
    rw [smoothInd, show (1 : ℝ) - (volume (S ∩ closedBall x r)).toReal /
        (volume (closedBall (0 : Plane) r)).toReal =
        ((volume (closedBall (0 : Plane) r)).toReal - (volume (S ∩ closedBall x r)).toReal) /
          (volume (closedBall (0 : Plane) r)).toReal by
      have hpos : (volume (closedBall (0 : Plane) r)).toReal ≠ 0 :=
        (ENNReal.toReal_pos hBpos hBfin).ne'
      field_simp]
    have hle : volume (S ∩ closedBall x r) ≤ volume (closedBall (0 : Plane) r) := by
      rw [← volume_closedBall_eq_zero x r]
      exact measure_mono inter_subset_right
    have hsub : (volume (closedBall (0 : Plane) r) - volume (S ∩ closedBall x r)).toReal =
        (volume (closedBall (0 : Plane) r)).toReal - (volume (S ∩ closedBall x r)).toReal :=
      ENNReal.toReal_sub_of_le hle hBfin
    rw [← hsub, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hBpos hBfin),
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hBfin), ENNReal.ofReal_toReal hBfin,
      div_eq_mul_inv, mul_comm]
  · have hfn : (fun v : Plane => (S ∆ ((fun z => z + v) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) x) =
        ((fun v : Plane => x + v) ⁻¹' S).indicator (1 : Plane → ℝ≥0∞) := by
      ext v
      by_cases hxv : x + v ∈ S
      · have h1 : x ∈ S ∆ ((fun z => z + v) ⁻¹' S) := by
          simp [Set.mem_symmDiff, hx, hxv]
        have h2 : v ∈ (fun v : Plane => x + v) ⁻¹' S := hxv
        simp [h1, h2]
      · have h1 : x ∉ S ∆ ((fun z => z + v) ⁻¹' S) := by
          simp [Set.mem_symmDiff, hx, hxv]
        have h2 : v ∉ (fun v : Plane => x + v) ⁻¹' S := hxv
        simp [h1, h2]
    rw [hfn, lintegral_indicator hmeas_pre]
    simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hmeas_pre, hvol_inter]
    rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg hIcc.1, smoothInd,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hBpos hBfin),
      ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_right
        (by rw [volume_closedBall_eq_zero]; exact hBfin)),
      ENNReal.ofReal_toReal hBfin, div_eq_mul_inv, mul_comm]

private lemma lintegral_approx_le (S : Set Plane) (hS : MeasurableSet S)
    (c : Plane) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞}
    (hδ : ∀ v ∈ closedBall (0 : Plane) r,
      volume ((S ∆ ((fun z => z + v) ⁻¹' S)) ∩ closedBall c 1) ≤ δ) :
    ∫⁻ x in closedBall c 1, ENNReal.ofReal |S.indicator (1 : Plane → ℝ) x - smoothInd S r x| ≤ δ := by
  have hBpos : volume (closedBall (0 : Plane) r) ≠ 0 := (volume_closedBall_pos hr).ne'
  have hBfin : volume (closedBall (0 : Plane) r) ≠ ∞ := (measure_closedBall_lt_top ..).ne
  simp_rw [ofReal_abs_ind_sub_smoothInd S hS hr]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hBpos)]
  let E : Set (Plane × Plane) := {p | p.1 ∈ S ∆ ((fun z => z + p.2) ⁻¹' S)}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {p : Plane × Plane | p.1 ∈ S} := continuous_fst.measurable hS
    have h2 : MeasurableSet {p : Plane × Plane | p.1 + p.2 ∈ S} :=
      (continuous_fst.add continuous_snd).measurable hS
    have heq : E = ({p : Plane × Plane | p.1 ∈ S} \ {p | p.1 + p.2 ∈ S}) ∪
        ({p | p.1 + p.2 ∈ S} \ {p | p.1 ∈ S}) := by
      ext p; simp [E, Set.mem_symmDiff]
    rw [heq]
    exact (h1.diff h2).union (h2.diff h1)
  have hf : Measurable (fun p : Plane × Plane =>
      (S ∆ ((fun z => z + p.2) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) p.1) := by
    have heq : (fun p : Plane × Plane =>
        (S ∆ ((fun z => z + p.2) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) p.1) =
        E.indicator (1 : Plane × Plane → ℝ≥0∞) := by
      ext p
      by_cases hp : p ∈ E
      · have hp' : p.1 ∈ S ∆ ((fun z => z + p.2) ⁻¹' S) := hp
        simp [hp, hp']
      · have hp' : p.1 ∉ S ∆ ((fun z => z + p.2) ⁻¹' S) := hp
        simp [hp, hp']
    rw [heq]
    exact measurable_const.indicator hE
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have hinner : ∀ v ∈ closedBall (0 : Plane) r,
      ∫⁻ x in closedBall c 1,
        (S ∆ ((fun z => z + v) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) x ≤ δ := by
    intro v hv
    have hm : MeasurableSet (S ∆ ((fun z => z + v) ⁻¹' S)) :=
      hS.symmDiff ((continuous_id.add continuous_const).measurable hS)
    rw [lintegral_indicator hm]
    simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hm]
    exact hδ v hv
  calc
    (volume (closedBall (0 : Plane) r))⁻¹ *
        ∫⁻ v in closedBall (0 : Plane) r,
          ∫⁻ x in closedBall c 1,
            (S ∆ ((fun z => z + v) ⁻¹' S)).indicator (1 : Plane → ℝ≥0∞) x
      ≤ (volume (closedBall (0 : Plane) r))⁻¹ *
          ∫⁻ _ in closedBall (0 : Plane) r, δ :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' isClosed_closedBall.measurableSet hinner) zero_le
    _ = (volume (closedBall (0 : Plane) r))⁻¹ * (δ * volume (closedBall (0 : Plane) r)) := by
        rw [setLIntegral_const]
    _ = δ := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hBpos hBfin, mul_one]

private lemma volume_symmDiff_inter_eq_lintegral (S T : Set Plane)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (D : Set Plane) :
    volume ((S ∆ T) ∩ D) =
      ∫⁻ x in D, ENNReal.ofReal |S.indicator (1 : Plane → ℝ) x - T.indicator (1 : Plane → ℝ) x| := by
  have heq : (fun x : Plane =>
      ENNReal.ofReal |S.indicator (1 : Plane → ℝ) x - T.indicator (1 : Plane → ℝ) x|) =
      (S ∆ T).indicator (1 : Plane → ℝ≥0∞) := by
    ext x
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
      simp [Set.mem_symmDiff, hs, ht]
  rw [heq, lintegral_indicator (hS.symmDiff hT)]
  simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply (hS.symmDiff hT)]

private lemma exists_infinite_subseq_of_finite_color {α : Type*} [Finite α]
    (col : ℕ → α) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i j, col (τ i) = col (τ j) := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber col
  have hinf : {n : ℕ | col n = a}.Infinite := by
    have hbij : Set.Infinite (Set.range (Subtype.val : col ⁻¹' {a} → ℕ)) :=
      Set.infinite_range_of_injective Subtype.val_injective
    simpa [Set.preimage, Set.mem_singleton_iff] using hbij
  refine ⟨Nat.nth (fun n => col n = a), Nat.nth_strictMono hinf, fun i j => ?_⟩
  rw [Nat.nth_mem_of_infinite hinf i, Nat.nth_mem_of_infinite hinf j]

private lemma one_disk_subseq (A : ℕ → Set Plane) (hA : ∀ n, MeasurableSet (A n))
    (c : Plane)
    (hu : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall c 1) < ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) (ψ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i j,
      volume ((A (ψ (τ i)) ∆ A (ψ (τ j))) ∩ closedBall c 1) ≤ ε := by
  have hDfin : volume (closedBall c 1) ≠ ∞ := (measure_closedBall_lt_top ..).ne
  have hDpos : 0 < (volume (closedBall c 1)).toReal :=
    ENNReal.toReal_pos (by rw [volume_closedBall_eq_zero]; exact (volume_closedBall_pos zero_lt_one).ne')
      hDfin
  -- Choose real tolerance δ0 > 0 with 5 * ofReal δ0 ≤ ε
  obtain ⟨δ0, hδ0_pos, hδ0_le⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ 5 * ENNReal.ofReal δ0 ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 5, by positivity, ?_⟩
      rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]
      have h5 : (5 : ℝ) * (ε.toReal / 5) = ε.toReal := by ring
      rw [h5, ENNReal.ofReal_toReal htop]
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ0 := ENNReal.ofReal_pos.mpr hδ0_pos
  -- Choose r > 0 from uniform translation continuity
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.eventually_nhds_iff.mp (hu (ENNReal.ofReal δ0) hδpos)
  set r : ℝ := r0 / 2 with hr_def
  have hr : 0 < r := half_pos hr0_pos
  have hr_mem : ∀ v ∈ closedBall (0 : Plane) r, ∀ n,
      volume ((A n ∆ ((fun z => z + v) ⁻¹' A n)) ∩ closedBall c 1) ≤ ENNReal.ofReal δ0 := by
    intro v hv n
    have hlt : dist v 0 < r0 := (mem_closedBall.mp hv).trans_lt (by linarith [hr_def])
    exact (hr0 hlt n).le
  -- Choose η > 0 so that smoothInd varies by at most δ0 / (volume D).toReal on η-balls
  set α : ℝ := δ0 / (volume (closedBall c 1)).toReal
  have hα_pos : 0 < α := div_pos hδ0_pos hDpos
  have hBpos : 0 < (volume (closedBall (0 : Plane) r)).toReal :=
    ENNReal.toReal_pos (volume_closedBall_pos hr).ne' (measure_closedBall_lt_top ..).ne
  have hcontR : Continuous (fun R : ℝ => (volume (closedBall (0 : Plane) R)).toReal) := by
    have hc1 : Continuous (fun R : ℝ => volume (closedBall (0 : Plane) R)) := by
      have cp : Continuous (fun R : ℝ => ((0 : Plane), R)) := continuous_const.prodMk continuous_id
      simpa only [univ_inter, Function.comp_def] using
        (continuous_disk_area univ).comp (f := fun R : ℝ => ((0 : Plane), R)) cp
    exact continuous_iff_continuousAt.mpr fun R =>
      (ENNReal.continuousAt_toReal
        (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R)).ne).comp
        (f := fun t : ℝ => volume (closedBall (0 : Plane) t)) hc1.continuousAt
  have hcontDiff : Continuous (fun η : ℝ =>
      ((volume (closedBall (0 : Plane) (r + η))).toReal -
        (volume (closedBall (0 : Plane) (r - η))).toReal) /
        (volume (closedBall (0 : Plane) r)).toReal) :=
    ((hcontR.comp (continuous_const.add continuous_id)).sub
      (hcontR.comp (continuous_const.sub continuous_id))).div_const _
  have hdiff0 : ((volume (closedBall (0 : Plane) (r + 0))).toReal -
      (volume (closedBall (0 : Plane) (r - 0))).toReal) /
      (volume (closedBall (0 : Plane) r)).toReal = 0 := by simp
  have hev_η : ∀ᶠ η : ℝ in 𝓝 0,
      ((volume (closedBall (0 : Plane) (r + η))).toReal -
        (volume (closedBall (0 : Plane) (r - η))).toReal) /
        (volume (closedBall (0 : Plane) r)).toReal < α :=
    hcontDiff.continuousAt.eventually_lt continuousAt_const (by linarith)
  obtain ⟨η0, hη0_pos, hη0⟩ := Metric.eventually_nhds_iff.mp hev_η
  set η : ℝ := η0 / 2 with hη_def
  have hη_pos : 0 < η := half_pos hη0_pos
  have hη_bound : ((volume (closedBall (0 : Plane) (r + η)) -
      volume (closedBall (0 : Plane) (r - η))).toReal) /
      (volume (closedBall (0 : Plane) r)).toReal ≤ α := by
    have hsub_tr : (volume (closedBall (0 : Plane) (r + η)) -
        volume (closedBall (0 : Plane) (r - η))).toReal =
        (volume (closedBall (0 : Plane) (r + η))).toReal -
          (volume (closedBall (0 : Plane) (r - η))).toReal :=
      ENNReal.toReal_sub_of_le (measure_mono (closedBall_subset_closedBall (by linarith)))
        (measure_closedBall_lt_top ..).ne
    rw [hsub_tr]
    have hdist : dist η 0 < η0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      linarith [hη_def]
    exact (hη0 hdist).le
  -- Cover compact closedBall c 1 by finitely many balls of radius η
  have hcover : closedBall c 1 ⊆ ⋃ p ∈ closedBall c 1, ball p η := fun x hx =>
    mem_biUnion hx (mem_ball_self hη_pos)
  obtain ⟨F, -, hFfin, hFcov⟩ := (isCompact_closedBall c 1).elim_finite_subcover_image
    (fun p _ => isOpen_ball) hcover
  haveI : Finite F := hFfin.to_subtype
  -- Choose M : ℕ with 1 / M ≤ α
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / α)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < 1 / α := one_div_pos.mpr hα_pos
    exact_mod_cast (this.trans hM)
  have hM_inv : (1 : ℝ) / M ≤ α := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    rw [div_le_iff₀ hM']
    have h1 := (div_lt_iff₀ hα_pos).mp hM
    linarith
  -- Color each k : ℕ by binning smoothInd (A (ψ k)) r p into Fin (M + 1) for p ∈ F
  let col : ℕ → (F → Fin (M + 1)) := fun k p =>
    ⟨min M ⌊(M : ℝ) * smoothInd (A (ψ k)) r p.1⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  obtain ⟨τ, hτ, hcol⟩ := exists_infinite_subseq_of_finite_color col
  refine ⟨τ, hτ, fun i j => ?_⟩
  set m := ψ (τ i)
  set n := ψ (τ j)
  have hgrid : ∀ p ∈ F, |smoothInd (A m) r p - smoothInd (A n) r p| ≤ α := by
    intro p hp
    have heq := congrArg (fun f => (f ⟨p, hp⟩).val) (hcol i j)
    dsimp only [col] at heq
    have hm_Icc := smoothInd_mem_Icc (A m) hr p
    have hn_Icc := smoothInd_mem_Icc (A n) hr p
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hfl_le (S : Set Plane) : ⌊(M : ℝ) * smoothInd S r p⌋₊ ≤ M := by
      have h1 : (M : ℝ) * smoothInd S r p ≤ M := by
        nlinarith [(smoothInd_mem_Icc S hr p).2]
      exact Nat.floor_le_of_le h1
    rw [min_eq_right (hfl_le (A m)), min_eq_right (hfl_le (A n))] at heq
    have hm1 : (⌊(M : ℝ) * smoothInd (A m) r p⌋₊ : ℝ) ≤ (M : ℝ) * smoothInd (A m) r p :=
      Nat.floor_le (mul_nonneg hM'.le hm_Icc.1)
    have hm2 : (M : ℝ) * smoothInd (A m) r p < (⌊(M : ℝ) * smoothInd (A m) r p⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn1 : (⌊(M : ℝ) * smoothInd (A n) r p⌋₊ : ℝ) ≤ (M : ℝ) * smoothInd (A n) r p :=
      Nat.floor_le (mul_nonneg hM'.le hn_Icc.1)
    have hn2 : (M : ℝ) * smoothInd (A n) r p < (⌊(M : ℝ) * smoothInd (A n) r p⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : (⌊(M : ℝ) * smoothInd (A m) r p⌋₊ : ℝ) =
        (⌊(M : ℝ) * smoothInd (A n) r p⌋₊ : ℝ) := by exact_mod_cast heq
    have habs : |(M : ℝ) * smoothInd (A m) r p - (M : ℝ) * smoothInd (A n) r p| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have habs' : |smoothInd (A m) r p - smoothInd (A n) r p| ≤ 1 / M := by
      rw [le_div_iff₀ hM', mul_comm]
      have : (M : ℝ) * |smoothInd (A m) r p - smoothInd (A n) r p| =
          |(M : ℝ) * smoothInd (A m) r p - (M : ℝ) * smoothInd (A n) r p| := by
        rw [← mul_sub, abs_mul, abs_of_pos hM']
      linarith
    exact habs'.trans hM_inv
  have hpt : ∀ x ∈ closedBall c 1, |smoothInd (A m) r x - smoothInd (A n) r x| ≤ 3 * α := by
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp (hFcov hx)
    have hdist : dist x p ≤ η := (mem_ball.mp hxp).le
    have h1 := (smoothInd_diff_le (A m) hr hη_pos.le hdist).trans hη_bound
    have h2 := hgrid p hpF
    have h3 := (smoothInd_diff_le (A n) hr hη_pos.le hdist).trans hη_bound
    have ha := abs_sub_le (smoothInd (A m) r x) (smoothInd (A m) r p) (smoothInd (A n) r x)
    have hb := abs_sub_le (smoothInd (A m) r p) (smoothInd (A n) r p) (smoothInd (A n) r x)
    rw [abs_sub_comm (smoothInd (A n) r p)] at hb
    linarith
  have htri_ind : ∀ x ∈ closedBall c 1,
      ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - (A n).indicator (1 : Plane → ℝ) x| ≤
        ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x| +
        ENNReal.ofReal (3 * α) +
        ENNReal.ofReal |(A n).indicator (1 : Plane → ℝ) x - smoothInd (A n) r x| := by
    intro x hx
    have h3 := hpt x hx
    have hreal : |(A m).indicator (1 : Plane → ℝ) x - (A n).indicator (1 : Plane → ℝ) x| ≤
        |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x| +
        3 * α +
        |(A n).indicator (1 : Plane → ℝ) x - smoothInd (A n) r x| := by
      have h1 : |(A m).indicator (1 : Plane → ℝ) x - (A n).indicator (1 : Plane → ℝ) x| ≤
          |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x| +
          |smoothInd (A m) r x - smoothInd (A n) r x| +
          |smoothInd (A n) r x - (A n).indicator (1 : Plane → ℝ) x| := by
        have ha := abs_sub_le ((A m).indicator (1 : Plane → ℝ) x) (smoothInd (A m) r x)
          ((A n).indicator (1 : Plane → ℝ) x)
        have hb := abs_sub_le (smoothInd (A m) r x) (smoothInd (A n) r x)
          ((A n).indicator (1 : Plane → ℝ) x)
        linarith
      rw [abs_sub_comm (smoothInd (A n) r x)] at h1
      linarith
    calc ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - (A n).indicator (1 : Plane → ℝ) x|
        ≤ ENNReal.ofReal (|(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x| +
            3 * α + |(A n).indicator (1 : Plane → ℝ) x - smoothInd (A n) r x|) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (by positivity)) (abs_nonneg _),
            ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  rw [volume_symmDiff_inter_eq_lintegral (A m) (A n) (hA m) (hA n)]
  have hmid : ∫⁻ _ in closedBall c 1, ENNReal.ofReal (3 * α) = 3 * ENNReal.ofReal δ0 := by
    rw [setLIntegral_const, ← ENNReal.ofReal_toReal hDfin,
      ← ENNReal.ofReal_mul (by positivity)]
    have hcalc : 3 * α * (volume (closedBall c 1)).toReal = 3 * δ0 := by
      simp only [α]
      field_simp [hDpos.ne']
    rw [hcalc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hm_app := lintegral_approx_le (A m) (hA m) c hr (fun v hv => hr_mem v hv m)
  have hn_app := lintegral_approx_le (A n) (hA n) c hr (fun v hv => hr_mem v hv n)
  have hm_meas : Measurable (fun x : Plane =>
      ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x|) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.indicator (hA m)).sub
        ((ENNReal.measurable_toReal.comp
          ((continuous_disk_area (A m)).comp
            (continuous_id.prodMk continuous_const)).measurable).div_const _)).abs
  calc
    ∫⁻ x in closedBall c 1,
        ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - (A n).indicator (1 : Plane → ℝ) x|
      ≤ ∫⁻ x in closedBall c 1,
          (ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x| +
          ENNReal.ofReal (3 * α) +
          ENNReal.ofReal |(A n).indicator (1 : Plane → ℝ) x - smoothInd (A n) r x|) :=
        setLIntegral_mono' isClosed_closedBall.measurableSet htri_ind
    _ ≤ (∫⁻ x in closedBall c 1,
            ENNReal.ofReal |(A m).indicator (1 : Plane → ℝ) x - smoothInd (A m) r x|) +
        (∫⁻ _ in closedBall c 1, ENNReal.ofReal (3 * α)) +
        (∫⁻ x in closedBall c 1,
            ENNReal.ofReal |(A n).indicator (1 : Plane → ℝ) x - smoothInd (A n) r x|) := by
        refine (lintegral_add_left' (hm_meas.add measurable_const).aemeasurable _).le.trans ?_
        gcongr
        exact (lintegral_add_left' hm_meas.aemeasurable _).le
    _ ≤ ENNReal.ofReal δ0 + 3 * ENNReal.ofReal δ0 + ENNReal.ofReal δ0 := by
        rw [hmid]
        gcongr
    _ = 5 * ENNReal.ofReal δ0 := by ring
    _ ≤ ε := hδ0_le

private lemma multi_disk_subseq (d : ℕ → Plane) (A : ℕ → Set Plane)
    (hA : ∀ n, MeasurableSet (A n))
    (hu : ∀ k (ε : ℝ≥0∞), 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 1) < ε)
    (r : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) (ψ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k ≤ r, ∀ i j,
      volume ((A (ψ (τ i)) ∆ A (ψ (τ j))) ∩ closedBall (d k) 1) ≤ ε := by
  induction r generalizing ψ with
  | zero =>
    obtain ⟨τ, hτ, h⟩ := one_disk_subseq A hA (d 0) (hu 0) hε ψ
    exact ⟨τ, hτ, fun k hk => by rw [Nat.le_zero.mp hk]; exact h⟩
  | succ r ih =>
    obtain ⟨τ1, hτ1, h1⟩ := ih ψ
    obtain ⟨τ2, hτ2, h2⟩ := one_disk_subseq A hA (d (r + 1)) (hu (r + 1)) hε (ψ ∘ τ1)
    refine ⟨τ1 ∘ τ2, hτ1.comp hτ2, fun k hk i j => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact h1 k (Nat.lt_succ_iff.mp hlt) (τ2 i) (τ2 j)
    · exact h2 i j

end OMA.P_mo_219860_R1_H2

theorem OMA.solution : OMA.R_mo_219860_R1.H2 := by
  intro d A _ hA hu
  -- Recursively define nested strictly monotone subsequences ψ : ℕ → (ℕ → ℕ)
  have hstep : ∀ (r : ℕ) (ψ : ℕ → ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k ≤ r, ∀ i j,
        volume ((A (ψ (τ i)) ∆ A (ψ (τ j))) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ r := by
    intro r ψ
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ r := by
      exact ENNReal.pow_pos (by norm_num) r
    exact OMA.P_mo_219860_R1_H2.multi_disk_subseq d A hA hu r hpos ψ
  choose step hstep_mono hstep_bound using hstep
  let seq : ℕ → (ℕ → ℕ) := Nat.rec (step 0 id) (fun r prev => prev ∘ step (r + 1) prev)
  have hseq_mono : ∀ r, StrictMono (seq r) := by
    intro r
    induction r with
    | zero => exact hstep_mono 0 id
    | succ r ih => exact ih.comp (hstep_mono (r + 1) (seq r))
  have hseq_sub : ∀ r m, r ≤ m → ∃ f : ℕ → ℕ, StrictMono f ∧ seq m = seq r ∘ f := by
    intro r m hrm
    induction m, hrm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m hrm ih =>
      obtain ⟨f, hf, hfeq⟩ := ih
      refine ⟨f ∘ step (m + 1) (seq m), hf.comp (hstep_mono (m + 1) (seq m)), ?_⟩
      change seq m ∘ step (m + 1) (seq m) = seq r ∘ (f ∘ step (m + 1) (seq m))
      rw [hfeq, Function.comp_assoc]
  have hseq_bound : ∀ r k, k ≤ r → ∀ i j,
      volume ((A (seq r i) ∆ A (seq r j)) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ r := by
    intro r k hkr i j
    cases r with
    | zero => exact hstep_bound 0 id k hkr i j
    | succ r => exact hstep_bound (r + 1) (seq r) k hkr i j
  let φ : ℕ → ℕ := fun n => seq n n
  have hφ_mono : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change seq n n < seq n (step (n + 1) (seq n) (n + 1))
    apply hseq_mono n
    exact lt_of_lt_of_le (Nat.lt_succ_self n) ((hstep_mono (n + 1) (seq n)).id_le (n + 1))
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  have htail : ∀ n, k ≤ n →
      volume ((A (φ n) ∆ A (φ (n + 1))) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n hkn
    obtain ⟨f, -, hf⟩ := hseq_sub n (n + 1) (Nat.le_succ n)
    have h1 : φ (n + 1) = seq n (f (n + 1)) := by
      change seq (n + 1) (n + 1) = seq n (f (n + 1))
      rw [hf]; rfl
    rw [h1]
    exact hseq_bound n k hkn n (f (n + 1))
  have hbound : ∀ n, volume ((A (φ n) ∆ A (φ (n + 1))) ∩ closedBall (d k) 1) ≤
      (if n < k then volume (closedBall (d k) 1) else 0) + (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    by_cases hnk : n < k
    · rw [if_pos hnk]
      exact (measure_mono inter_subset_right).trans le_self_add
    · rw [if_neg hnk, zero_add]
      exact htail n (not_lt.mp hnk)
  have hsum_le : (∑' n, volume ((A (φ n) ∆ A (φ (n + 1))) ∩ closedBall (d k) 1)) ≤
      (∑' n, (if n < k then volume (closedBall (d k) 1) else 0)) +
        ∑' n, (1 / 2 : ℝ≥0∞) ^ n := by
    calc (∑' n, volume ((A (φ n) ∆ A (φ (n + 1))) ∩ closedBall (d k) 1))
        ≤ ∑' n, ((if n < k then volume (closedBall (d k) 1) else 0) + (1 / 2 : ℝ≥0∞) ^ n) :=
          ENNReal.tsum_le_tsum hbound
      _ = _ := ENNReal.tsum_add
  have hfin1 : (∑' n, (if n < k then volume (closedBall (d k) 1) else 0)) ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn => if_neg (by simpa [Finset.mem_range] using hn))]
    exact ENNReal.sum_ne_top.mpr fun n _ => by
      split_ifs
      · exact (measure_closedBall_lt_top ..).ne
      · exact ENNReal.zero_ne_top
  have hfin2 : (∑' n, (1 / 2 : ℝ≥0∞) ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.sub_half ENNReal.one_ne_top]
    norm_num
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hsum_le
