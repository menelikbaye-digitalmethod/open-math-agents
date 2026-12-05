import OMAStatements.S_arxiv_2609_27384
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2609_27384
open scoped ENNReal
namespace MarkedScores
noncomputable section

private def c : Constants := ⟨0, 3, 1, 1, 1/2, 1/2, 1/2, 1/4, by norm_num⟩
private def unif (s : ℝ) : Measure ℝ := volume.restrict (Ioc s (s+1))
private def half : ℝ≥0∞ := 2⁻¹
private def kernel (s : ℝ) : Measure ℝ :=
  if s < 1 then half • unif s + half • Measure.dirac (s+4)
  else if s = 1 then unif 1 else Measure.dirac s

private theorem uniformMass (s : ℝ) : unif s univ = 1 := by simp [unif, Real.volume_Ioc]
private theorem halfsum : half + half = 1 := by rw [← two_mul, half]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem kernelMeas : Measurable kernel := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hu : Measurable (fun s : ℝ => unif s A) := by
    have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 ≤ p.1+1} :=
      (hA.preimage measurable_snd).inter ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const 1)))
    have eq (s : ℝ) : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 ≤ p.1+1} = A ∩ Ioc s (s+1) := rfl
    simpa only [unif, Measure.restrict_apply hA, eq] using measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h
  have hd : Measurable (fun s : ℝ => Measure.dirac s A) :=
    (Measure.measurable_coe hA).comp Measure.measurable_dirac
  have hshift := hd.comp (measurable_id.add_const (4:ℝ))
  have kk (s : ℝ) : kernel s A = if s<1 then half*unif s A + half*Measure.dirac (s+4) A else if s=1 then unif 1 A else Measure.dirac s A := by
    unfold kernel; split_ifs <;> simp [Measure.smul_apply, smul_eq_mul]
  simp_rw [kk]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_const.mul hu).add (measurable_const.mul hshift))
    (Measurable.ite (measurableSet_singleton 1) measurable_const hd)

private theorem leftEdge (s : ℝ) : unif s (Iio s) = 0 := by
  rw [unif, Measure.restrict_apply measurableSet_Iio]
  have hs : Iio s ∩ Ioc s (s+1) = ∅ := by ext y; simp; grind
  simp [hs]

private theorem nearEdge (s y : ℝ) (h : s < y) : 0 < unif s (Iio y) := by
  rw [unif, Measure.restrict_apply measurableSet_Iio]
  let z := min y (s+1)
  have hz : s < z := lt_min h (by linarith)
  have inc : Ioo s z ⊆ Iio y ∩ Ioc s (s+1) := by
    intro x hx
    exact ⟨hx.2.trans_le (min_le_left _ _), hx.1, hx.2.le.trans (min_le_right _ _)⟩
  exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using ENNReal.ofReal_pos.mpr (sub_pos.mpr hz)) (measure_mono inc)

private theorem massOne (s : ℝ) : kernel s univ = 1 := by
  unfold kernel
  split_ifs <;> simp [Measure.smul_apply, uniformMass, smul_eq_mul, halfsum]

private theorem edge (s : ℝ) : kernel s (Iio s) = 0 ∧ ∀ y > s, 0 < kernel s (Iio y) := by
  by_cases hs : s < 1
  · constructor
    · simp [kernel, hs, Measure.smul_apply, smul_eq_mul, leftEdge, Measure.dirac_apply' _ measurableSet_Iio,
        show ¬s+4 < s by linarith]
    · intro y hy
      simp only [kernel, hs, if_true, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num [half]) (nearEdge s y hy).ne')) (le_add_right le_rfl)
  · by_cases h : s = 1
    · subst s
      simpa [kernel] using And.intro (leftEdge 1) (nearEdge 1)
    · simp [kernel, hs, h, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_apply]
      intro y hy; simp [hy]

private theorem valid : candidate kernel id := by
  refine ⟨kernelMeas, ?_, fun s _ => edge s, fun _ _ _ _ h => h⟩
  intro s hs
  exact ⟨(massOne s).le, measure_mono_null (Iio_subset_Iio hs) (edge s).1⟩

private def low : Set ℝ := Icc 0 (1/4)
private def band (A : Set ℝ) : Set ℝ := (fun y : ℝ => y-4) ⁻¹' (A ∩ low)

private theorem bandMeas {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (band A) :=
  (hA.inter measurableSet_Icc).preimage (measurable_id.sub_const _)

private theorem unifBand (A : Set ℝ) (hA : MeasurableSet A) {s : ℝ} (hs : s ≤ 2) :
    unif s (band A) = 0 := by
  rw [unif, Measure.restrict_apply (bandMeas hA)]
  have hh : band A ∩ Ioc s (s+1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨_, h₁, _⟩, _, h₂⟩
    change 0 ≤ y-4 at h₁
    linarith
  simp [hh]

private theorem marker (A : Set ℝ) (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Icc 0 2) :
    kernel s (band A) = (A ∩ low).indicator (fun _ => half) s := by
  by_cases h : s < 1
  · have key : s+4 ∈ band A ↔ s ∈ A ∩ low := by simp [band]
    simp only [kernel, h, if_true, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      unifBand A hA hs.2, mul_zero, zero_add, Measure.dirac_apply' _ (bandMeas hA),
      Set.indicator_apply, key]
    by_cases hb : s ∈ A ∩ low
    · simp [Set.indicator_of_mem hb, Set.indicator_of_mem (key.mpr hb)]
    · simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb (key.mp h))]
  · have away : s ∉ A ∩ low := by
      rintro ⟨_, _, hu⟩
      change s ≤ 1/4 at hu
      linarith
    have empty : s ∉ band A := by
      rintro ⟨_, hl, _⟩
      change 0 ≤ s-4 at hl
      linarith [hs.2]
    rw [Set.indicator_of_notMem away]
    by_cases he : s = 1
    · subst s
      simpa [kernel] using unifBand A hA (s:=1) (by norm_num)
    · simp [kernel, h, he, Measure.dirac_apply' _ (bandMeas hA), empty]

private theorem observed (F : Measure ℝ) (hF : prior 2 F) (A : Set ℝ) (hA : MeasurableSet A) :
    F.bind kernel (band A) = half * F (A ∩ low) := by
  rw [Measure.bind_apply (bandMeas hA) kernelMeas.aemeasurable]
  change (∫⁻ s, kernel s (band A) ∂F) = _
  calc
    _ = ∫⁻ s, (A ∩ low).indicator (fun _ => half) s ∂F := lintegral_congr_ae (hF.2.mono (fun _ hs => marker A hA hs))
    _ = _ := by rw [lintegral_indicator (show MeasurableSet (A∩low) from hA.inter measurableSet_Icc)]; simp

private theorem identifiable (F G : Measure ℝ) (hF : prior 2 F) (hG : prior 2 G)
    (he : F.bind kernel = G.bind kernel) : F.restrict low = G.restrict low := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  have h := congrArg (fun μ : Measure ℝ => μ (band A)) he
  rw [observed F hF A hA, observed G hG A hA] at h
  exact (ENNReal.mul_right_inj (by norm_num [half]) (by norm_num [half])).mp h

private theorem same : (Measure.dirac (1:ℝ)).bind kernel = (unif 1).bind kernel := by
  have hh : kernel =ᵐ[unif 1] (Measure.dirac : ℝ → Measure ℝ) := by
    apply (ae_restrict_mem (μ:=volume) (s:=Ioc (1:ℝ) (1+1)) measurableSet_Ioc).mono
    intro s hs
    simp [kernel, not_lt.mpr hs.1.le, ne_of_gt hs.1]
  rw [Measure.bind_congr_right hh, Measure.bind_dirac, Measure.dirac_bind kernelMeas]
  simp [kernel]

end
end MarkedScores

open MarkedScores in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_27384.main) := by
  intro h
  have hId : ∀ F G, prior 2 F → prior 2 G → regular c kernel id F → regular c kernel id G →
      F.bind kernel = G.bind kernel → scale (F.restrict low) = scale (G.restrict low) ∧
        F low = G low := by
    intro F G hF hG _ _ he
    have e := identifiable F G hF hG he
    exact ⟨congrArg scale e, by simpa using congrArg (fun μ : Measure ℝ => μ univ) e⟩
  have p : prior 2 (Measure.dirac (1:ℝ)) := ⟨inferInstance, by simp⟩
  have q : prior 2 (unif 1) := by
    refine ⟨⟨uniformMass 1⟩, ?_⟩
    apply (ae_restrict_mem (μ:=volume) (s:=Ioc (1:ℝ) (1+1)) measurableSet_Ioc).mono
    rintro x ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  have e := (h c 2 (by norm_num) kernel id valid).mp hId _ _ p q same
  have bad := congrArg (fun μ : Measure ℝ => μ {1}) e
  simpa [unif, Measure.restrict_apply (measurableSet_singleton (1:ℝ)), Set.singleton_inter_of_notMem] using bad

