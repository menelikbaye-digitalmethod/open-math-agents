import OMAStatements.S_mo_408526

open MeasureTheory
open scoped ENNReal

namespace Mo408526Disproof

open OMA.S_mo_408526

private noncomputable def step4 (v1 v2 v3 v4 : ℝ) (q : ℝ) : ℝ :=
  if q < 1 / 4 then v1 else if q < 1 / 2 then v2 else if q < 3 / 4 then v3 else v4

private noncomputable def Qa : ℝ → ℝ := step4 (-2) (-1) 1 2
private noncomputable def Qb : ℝ → ℝ := step4 (-4) (-3) 3 4
private noncomputable def Qc : ℝ → ℝ := step4 (-3) (-1) 1 3
private noncomputable def Qd : ℝ → ℝ := step4 (-4) (-2) 2 4

private lemma monotone_step4 {v1 v2 v3 v4 : ℝ} (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) :
    Monotone (step4 v1 v2 v3 v4) := by
  intro x y hxy
  unfold step4
  split_ifs <;> linarith

private lemma monotone_Qa : Monotone Qa := monotone_step4 (by norm_num) (by norm_num) (by norm_num)
private lemma monotone_Qb : Monotone Qb := monotone_step4 (by norm_num) (by norm_num) (by norm_num)
private lemma monotone_Qc : Monotone Qc := monotone_step4 (by norm_num) (by norm_num) (by norm_num)
private lemma monotone_Qd : Monotone Qd := monotone_step4 (by norm_num) (by norm_num) (by norm_num)

private lemma intervalIntegrable_step4 {v1 v2 v3 v4 : ℝ}
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) (a b : ℝ) :
    IntervalIntegrable (step4 v1 v2 v3 v4) volume a b :=
  (monotone_step4 h12 h23 h34).intervalIntegrable

private lemma intervalIntegrable_Qa : IntervalIntegrable Qa volume 0 1 :=
  monotone_Qa.intervalIntegrable

private lemma intervalIntegrable_Qb : IntervalIntegrable Qb volume 0 1 :=
  monotone_Qb.intervalIntegrable

private lemma intervalIntegrable_Qc : IntervalIntegrable Qc volume 0 1 :=
  monotone_Qc.intervalIntegrable

private lemma intervalIntegrable_Qd : IntervalIntegrable Qd volume 0 1 :=
  monotone_Qd.intervalIntegrable

private lemma measurable_step4 (v1 v2 v3 v4 : ℝ) : Measurable (step4 v1 v2 v3 v4) := by
  unfold step4
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma ofReal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma half_mul_quarter : (1 / 2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = (1 / 8 : ℝ≥0∞) := by
  rw [one_div, one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma inv_two_mul_inv_four : (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma qlaw_step4 (v1 v2 v3 v4 : ℝ) :
    qlaw (step4 v1 v2 v3 v4) =
      (1 / 4 : ℝ≥0∞) •
        (Measure.dirac v1 + Measure.dirac v2 + Measure.dirac v3 + Measure.dirac v4) := by
  classical
  ext s hs
  rw [qlaw, Measure.map_apply (measurable_step4 v1 v2 v3 v4) hs,
    Measure.restrict_apply (measurable_step4 v1 v2 v3 v4 hs)]
  let I1 : Set ℝ := Set.Ico (0 : ℝ) (1 / 4)
  let I2 : Set ℝ := Set.Ico (1 / 4 : ℝ) (1 / 2)
  let I3 : Set ℝ := Set.Ico (1 / 2 : ℝ) (3 / 4)
  let I4 : Set ℝ := Set.Icc (3 / 4 : ℝ) 1
  have hIcc : Set.Icc (0 : ℝ) 1 = ((I1 ∪ I2) ∪ I3) ∪ I4 := by
    ext q
    simp only [I1, I2, I3, I4, Set.mem_Icc, Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h0, h1⟩
      by_cases hq1 : q < 1 / 4
      · exact Or.inl (Or.inl (Or.inl ⟨h0, hq1⟩))
      · by_cases hq2 : q < 1 / 2
        · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hq2⟩))
        · by_cases hq3 : q < 3 / 4
          · exact Or.inl (Or.inr ⟨by linarith, hq3⟩)
          · exact Or.inr ⟨by linarith, h1⟩
    · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hpre : step4 v1 v2 v3 v4 ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (((step4 v1 v2 v3 v4 ⁻¹' s ∩ I1) ∪ (step4 v1 v2 v3 v4 ⁻¹' s ∩ I2)) ∪
        (step4 v1 v2 v3 v4 ⁻¹' s ∩ I3)) ∪ (step4 v1 v2 v3 v4 ⁻¹' s ∩ I4) := by
    rw [hIcc]
    ext q
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have h1 : step4 v1 v2 v3 v4 ⁻¹' s ∩ I1 = if v1 ∈ s then I1 else ∅ := by
    by_cases hv : v1 ∈ s <;> simp only [hv, ↓reduceIte]
    · ext q
      simp only [I1, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_iff_right_iff_imp]
      intro ⟨_, hq⟩
      rw [step4, if_pos hq]
      exact hv
    · ext q
      simp only [I1, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hmem, _, hq⟩
      rw [step4, if_pos hq] at hmem
      exact hv hmem
  have h2 : step4 v1 v2 v3 v4 ⁻¹' s ∩ I2 = if v2 ∈ s then I2 else ∅ := by
    by_cases hv : v2 ∈ s <;> simp only [hv, ↓reduceIte]
    · ext q
      simp only [I2, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_iff_right_iff_imp]
      intro ⟨hq1, hq2⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      rw [step4, if_neg hnot1, if_pos hq2]
      exact hv
    · ext q
      simp only [I2, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hmem, hq1, hq2⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      rw [step4, if_neg hnot1, if_pos hq2] at hmem
      exact hv hmem
  have h3 : step4 v1 v2 v3 v4 ⁻¹' s ∩ I3 = if v3 ∈ s then I3 else ∅ := by
    by_cases hv : v3 ∈ s <;> simp only [hv, ↓reduceIte]
    · ext q
      simp only [I3, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_iff_right_iff_imp]
      intro ⟨hq1, hq2⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      have hnot2 : ¬ q < 1 / 2 := by linarith
      rw [step4, if_neg hnot1, if_neg hnot2, if_pos hq2]
      exact hv
    · ext q
      simp only [I3, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hmem, hq1, hq2⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      have hnot2 : ¬ q < 1 / 2 := by linarith
      rw [step4, if_neg hnot1, if_neg hnot2, if_pos hq2] at hmem
      exact hv hmem
  have h4 : step4 v1 v2 v3 v4 ⁻¹' s ∩ I4 = if v4 ∈ s then I4 else ∅ := by
    by_cases hv : v4 ∈ s <;> simp only [hv, ↓reduceIte]
    · ext q
      simp only [I4, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, and_iff_right_iff_imp]
      intro ⟨hq1, _⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      have hnot2 : ¬ q < 1 / 2 := by linarith
      have hnot3 : ¬ q < 3 / 4 := by linarith
      rw [step4, if_neg hnot1, if_neg hnot2, if_neg hnot3]
      exact hv
    · ext q
      simp only [I4, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hmem, hq1, _⟩
      have hnot1 : ¬ q < 1 / 4 := by linarith
      have hnot2 : ¬ q < 1 / 2 := by linarith
      have hnot3 : ¬ q < 3 / 4 := by linarith
      rw [step4, if_neg hnot1, if_neg hnot2, if_neg hnot3] at hmem
      exact hv hmem
  have hd12 : Disjoint (step4 v1 v2 v3 v4 ⁻¹' s ∩ I1) (step4 v1 v2 v3 v4 ⁻¹' s ∩ I2) := by
    rw [Set.disjoint_left]
    intro q ⟨_, hq1⟩ ⟨_, hq2⟩
    simp only [I1, I2, Set.mem_Ico] at hq1 hq2
    linarith
  have hd123 : Disjoint ((step4 v1 v2 v3 v4 ⁻¹' s ∩ I1) ∪ (step4 v1 v2 v3 v4 ⁻¹' s ∩ I2))
      (step4 v1 v2 v3 v4 ⁻¹' s ∩ I3) := by
    rw [Set.disjoint_left]
    rintro q (⟨_, hq1⟩ | ⟨_, hq2⟩) ⟨_, hq3⟩
    · simp only [I1, I3, Set.mem_Ico] at hq1 hq3; linarith
    · simp only [I2, I3, Set.mem_Ico] at hq2 hq3; linarith
  have hd1234 : Disjoint (((step4 v1 v2 v3 v4 ⁻¹' s ∩ I1) ∪ (step4 v1 v2 v3 v4 ⁻¹' s ∩ I2)) ∪
      (step4 v1 v2 v3 v4 ⁻¹' s ∩ I3)) (step4 v1 v2 v3 v4 ⁻¹' s ∩ I4) := by
    rw [Set.disjoint_left]
    rintro q ((⟨_, hq1⟩ | ⟨_, hq2⟩) | ⟨_, hq3⟩) ⟨_, hq4⟩
    · simp only [I1, I4, Set.mem_Ico, Set.mem_Icc] at hq1 hq4; linarith
    · simp only [I2, I4, Set.mem_Ico, Set.mem_Icc] at hq2 hq4; linarith
    · simp only [I3, I4, Set.mem_Ico, Set.mem_Icc] at hq3 hq4; linarith
  have hm2 : MeasurableSet (step4 v1 v2 v3 v4 ⁻¹' s ∩ I2) :=
    (measurable_step4 v1 v2 v3 v4 hs).inter measurableSet_Ico
  have hm3 : MeasurableSet (step4 v1 v2 v3 v4 ⁻¹' s ∩ I3) :=
    (measurable_step4 v1 v2 v3 v4 hs).inter measurableSet_Ico
  have hm4 : MeasurableSet (step4 v1 v2 v3 v4 ⁻¹' s ∩ I4) :=
    (measurable_step4 v1 v2 v3 v4 hs).inter measurableSet_Icc
  rw [hpre, measure_union hd1234 hm4, measure_union hd123 hm3, measure_union hd12 hm2,
    h1, h2, h3, h4]
  have hv1 : volume (if v1 ∈ s then I1 else ∅) = (1 / 4 : ℝ≥0∞) * s.indicator 1 v1 := by
    by_cases hv : v1 ∈ s
    · simp only [hv, ↓reduceIte, I1, Real.volume_Ico, sub_zero, Set.indicator_of_mem, Pi.one_apply,
        mul_one, ofReal_quarter]
    · simp [hv]
  have hv2 : volume (if v2 ∈ s then I2 else ∅) = (1 / 4 : ℝ≥0∞) * s.indicator 1 v2 := by
    by_cases hv : v2 ∈ s
    · simp only [hv, ↓reduceIte, I2, Real.volume_Ico, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
        Set.indicator_of_mem, Pi.one_apply, mul_one, ofReal_quarter]
    · simp [hv]
  have hv3 : volume (if v3 ∈ s then I3 else ∅) = (1 / 4 : ℝ≥0∞) * s.indicator 1 v3 := by
    by_cases hv : v3 ∈ s
    · simp only [hv, ↓reduceIte, I3, Real.volume_Ico, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
        Set.indicator_of_mem, Pi.one_apply, mul_one, ofReal_quarter]
    · simp [hv]
  have hv4 : volume (if v4 ∈ s then I4 else ∅) = (1 / 4 : ℝ≥0∞) * s.indicator 1 v4 := by
    by_cases hv : v4 ∈ s
    · simp only [hv, ↓reduceIte, I4, Real.volume_Icc, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
        Set.indicator_of_mem, Pi.one_apply, mul_one, ofReal_quarter]
    · simp [hv]
  rw [hv1, hv2, hv3, hv4]
  simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  ring

private noncomputable def μ0 : Measure (ℝ × Bool × Bool) :=
  (1 / 8 : ℝ≥0∞) •
    (Measure.dirac (-1, true, true) + Measure.dirac (1, true, true) +
     Measure.dirac (-2, true, false) + Measure.dirac (2, true, false) +
     Measure.dirac (-3, false, true) + Measure.dirac (3, false, true) +
     Measure.dirac (-4, false, false) + Measure.dirac (4, false, false))

private lemma isJoint_μ0 :
    IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4) Qa Qb Qc Qd μ0 := by
  have h14 : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := ofReal_quarter
  have h12 : ENNReal.ofReal (1 / 4 + 1 / 4 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num, ofReal_half]
  have h8_two : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ = 4⁻¹ := by
    rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h8_eight : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ = 1 := by
    rw [show (8 : ℝ≥0∞)⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ + 8⁻¹ = 8 * (8 : ℝ≥0∞)⁻¹ by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    simp [μ0, h8_eight]
  · rw [h14]
    have hm : MeasurableSet ({ω : ℝ × Bool × Bool | ω.2 = (true, true)}) :=
      measurable_snd (MeasurableSet.singleton _)
    simp [μ0, Measure.dirac_apply' _ hm, h8_two]
  · rw [h14]
    have hm : MeasurableSet ({ω : ℝ × Bool × Bool | ω.2 = (true, false)}) :=
      measurable_snd (MeasurableSet.singleton _)
    simp [μ0, Measure.dirac_apply' _ hm, h8_two]
  · rw [h14]
    have hm : MeasurableSet ({ω : ℝ × Bool × Bool | ω.2 = (false, true)}) :=
      measurable_snd (MeasurableSet.singleton _)
    simp [μ0, Measure.dirac_apply' _ hm, h8_two]
  · rw [h14]
    have hm : MeasurableSet ({ω : ℝ × Bool × Bool | ω.2 = (false, false)}) :=
      measurable_snd (MeasurableSet.singleton _)
    simp [μ0, Measure.dirac_apply' _ hm, h8_two]
  · ext s hs
    have hms : MeasurableSet (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true}) :=
      (measurable_fst hs).inter ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton _))
    have hind : ∀ (x : ℝ) (b : Bool),
        (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true}).indicator (1 : ℝ × Bool × Bool → ℝ≥0∞)
          (x, true, b) = s.indicator 1 x := by
      intro x b; by_cases hx : x ∈ s <;> simp [hx]
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      h12, Qa, qlaw_step4]
    simp [μ0, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hs, hind,
      ← mul_assoc, inv_two_mul_inv_four]
    ring
  · ext s hs
    have hms : MeasurableSet (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.1 = false}) :=
      (measurable_fst hs).inter ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton _))
    have hind : ∀ (x : ℝ) (b : Bool),
        (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.1 = false}).indicator (1 : ℝ × Bool × Bool → ℝ≥0∞)
          (x, false, b) = s.indicator 1 x := by
      intro x b; by_cases hx : x ∈ s <;> simp [hx]
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      h12, Qb, qlaw_step4]
    simp [μ0, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hs, hind,
      ← mul_assoc, inv_two_mul_inv_four]
    ring
  · ext s hs
    have hms : MeasurableSet (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.2 = true}) :=
      (measurable_fst hs).inter ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton _))
    have hind : ∀ (x : ℝ) (b : Bool),
        (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.2 = true}).indicator (1 : ℝ × Bool × Bool → ℝ≥0∞)
          (x, b, true) = s.indicator 1 x := by
      intro x b; by_cases hx : x ∈ s <;> simp [hx]
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      h12, Qc, qlaw_step4]
    simp [μ0, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hs, hind,
      ← mul_assoc, inv_two_mul_inv_four]
    ring
  · ext s hs
    have hms : MeasurableSet (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.2 = false}) :=
      (measurable_fst hs).inter ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton _))
    have hind : ∀ (x : ℝ) (b : Bool),
        (Prod.fst ⁻¹' s ∩ {ω : ℝ × Bool × Bool | ω.2.2 = false}).indicator (1 : ℝ × Bool × Bool → ℝ≥0∞)
          (x, b, false) = s.indicator 1 x := by
      intro x b; by_cases hx : x ∈ s <;> simp [hx]
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      h12, Qd, qlaw_step4]
    simp [μ0, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hs, hind,
      ← mul_assoc, inv_two_mul_inv_four]
    ring

private lemma integral_step4_0_quarter (v1 v2 v3 v4 : ℝ) :
    ∫ q in (0 : ℝ)..(1 / 4), step4 v1 v2 v3 v4 q = v1 / 4 := by
  have hcongr : ∫ q in (0 : ℝ)..(1 / 4), step4 v1 v2 v3 v4 q =
      ∫ _ in (0 : ℝ)..(1 / 4), v1 := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ q : ℝ ∂volume, q ≠ 1 / 4 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with q hq hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hlt : q < 1 / 4 := lt_of_le_of_ne hmem.2 hq
    unfold step4
    split_ifs <;> linarith [hmem.1, hlt]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_step4_quarter_half (v1 v2 v3 v4 : ℝ) :
    ∫ q in (1 / 4 : ℝ)..(1 / 2), step4 v1 v2 v3 v4 q = v2 / 4 := by
  have hcongr : ∫ q in (1 / 4 : ℝ)..(1 / 2), step4 v1 v2 v3 v4 q =
      ∫ _ in (1 / 4 : ℝ)..(1 / 2), v2 := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ q : ℝ ∂volume, q ≠ 1 / 2 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with q hq hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hlt : q < 1 / 2 := lt_of_le_of_ne hmem.2 hq
    unfold step4
    split_ifs <;> linarith [hmem.1, hlt]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_step4_half_three_quarter (v1 v2 v3 v4 : ℝ) :
    ∫ q in (1 / 2 : ℝ)..(3 / 4), step4 v1 v2 v3 v4 q = v3 / 4 := by
  have hcongr : ∫ q in (1 / 2 : ℝ)..(3 / 4), step4 v1 v2 v3 v4 q =
      ∫ _ in (1 / 2 : ℝ)..(3 / 4), v3 := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ q : ℝ ∂volume, q ≠ 3 / 4 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with q hq hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hlt : q < 3 / 4 := lt_of_le_of_ne hmem.2 hq
    unfold step4
    split_ifs <;> linarith [hmem.1, hlt]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_step4_three_quarter_1 (v1 v2 v3 v4 : ℝ) :
    ∫ q in (3 / 4 : ℝ)..1, step4 v1 v2 v3 v4 q = v4 / 4 := by
  have hcongr : ∫ q in (3 / 4 : ℝ)..1, step4 v1 v2 v3 v4 q =
      ∫ _ in (3 / 4 : ℝ)..1, v4 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with q hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    unfold step4
    split_ifs <;> linarith [hmem.1, hmem.2]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_step4_0_half {v1 v2 v3 v4 : ℝ}
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) :
    ∫ q in (0 : ℝ)..(1 / 2), step4 v1 v2 v3 v4 q = (v1 + v2) / 4 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_step4 h12 h23 h34 0 (1 / 4))
      (intervalIntegrable_step4 h12 h23 h34 (1 / 4) (1 / 2)),
    integral_step4_0_quarter, integral_step4_quarter_half]
  ring

private lemma integral_step4_half_1 {v1 v2 v3 v4 : ℝ}
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) :
    ∫ q in (1 / 2 : ℝ)..1, step4 v1 v2 v3 v4 q = (v3 + v4) / 4 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_step4 h12 h23 h34 (1 / 2) (3 / 4))
      (intervalIntegrable_step4 h12 h23 h34 (3 / 4) 1),
    integral_step4_half_three_quarter, integral_step4_three_quarter_1]
  ring

private lemma integral_step4_0_1 {v1 v2 v3 v4 : ℝ}
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) :
    ∫ q in (0 : ℝ)..1, step4 v1 v2 v3 v4 q = (v1 + v2 + v3 + v4) / 4 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_step4 h12 h23 h34 0 (1 / 2))
      (intervalIntegrable_step4 h12 h23 h34 (1 / 2) 1),
    integral_step4_0_half h12 h23 h34, integral_step4_half_1 h12 h23 h34]
  ring

private lemma integral_step4_rev_0_half {v1 v2 v3 v4 : ℝ}
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (h34 : v3 ≤ v4) :
    ∫ q in (0 : ℝ)..(1 / 2), step4 v1 v2 v3 v4 (1 - q) = (v3 + v4) / 4 := by
  rw [intervalIntegral.integral_comp_sub_left (step4 v1 v2 v3 v4) (1 : ℝ)]
  norm_num
  exact integral_step4_half_1 h12 h23 h34

private lemma bound_eq :
    bound 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4) Qa Qb Qc Qd = 3 / 8 := by
  unfold bound Qa Qb Qc Qd
  dsimp +zetaHave only
  have hdiv : (1 / 4 : ℝ) / (1 / 4 + 1 / 4) = 1 / 2 := by norm_num
  rw [hdiv]
  rw [integral_step4_0_1 (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_1 (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_1 (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_1 (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_rev_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_rev_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_rev_0_half (by norm_num) (by norm_num) (by norm_num),
      integral_step4_rev_0_half (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private lemma expXYZ_eq_zero {μ : Measure (ℝ × Bool × Bool)}
    (hμ : IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4) Qa Qb Qc Qd μ) :
    expXYZ 1 0 1 0 μ = 0 := by
  rcases hμ with ⟨_, _, _, _, _, hQa, _, hQc, hQd⟩
  have h12 : ENNReal.ofReal (1 / 4 + 1 / 4 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num, ofReal_half]
  let S_tt : Set (ℝ × Bool × Bool) := {ω | ω.2 = (true, true)}
  have hmeas_tt : MeasurableSet S_tt := measurable_snd (MeasurableSet.singleton _)
  let Aa : Set ℝ := {-2, -1, 1, 2}
  let Ac : Set ℝ := {-3, -1, 1, 3}
  have hAa_meas : MeasurableSet Aaᶜ :=
    (Set.Finite.measurableSet (by simp [Aa])).compl
  have hAc_meas : MeasurableSet Acᶜ :=
    (Set.Finite.measurableSet (by simp [Ac])).compl
  have hnull_a : μ (Prod.fst ⁻¹' Aaᶜ ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true}) = 0 := by
    have h := congr_arg (fun m : Measure ℝ => m Aaᶜ) hQa
    rw [Measure.map_apply measurable_fst hAa_meas, Measure.restrict_apply (measurable_fst hAa_meas),
      h12, Qa, qlaw_step4] at h
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hAa_meas,
      smul_eq_mul, Set.indicator_apply, Set.mem_compl_iff, Aa, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true, not_true_eq_false, ↓reduceIte, add_zero,
      mul_zero] at h
    exact h
  have hnull_c : μ (Prod.fst ⁻¹' Acᶜ ∩ {ω : ℝ × Bool × Bool | ω.2.2 = true}) = 0 := by
    have h := congr_arg (fun m : Measure ℝ => m Acᶜ) hQc
    rw [Measure.map_apply measurable_fst hAc_meas, Measure.restrict_apply (measurable_fst hAc_meas),
      h12, Qc, qlaw_step4] at h
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hAc_meas,
      smul_eq_mul, Set.indicator_apply, Set.mem_compl_iff, Ac, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true, not_true_eq_false, ↓reduceIte, add_zero,
      mul_zero] at h
    exact h
  let P : Set (ℝ × Bool × Bool) := {(-1, true, true), (1, true, true)}
  have hnull_diff : μ (S_tt \ P) = 0 := by
    have hsub : S_tt \ P ⊆
        (Prod.fst ⁻¹' Aaᶜ ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true}) ∪
        (Prod.fst ⁻¹' Acᶜ ∩ {ω : ℝ × Bool × Bool | ω.2.2 = true}) := by
      rintro ⟨x, b1, b2⟩ ⟨htt, hnotP⟩
      simp only [S_tt, Set.mem_ofPred_eq, Prod.mk.injEq] at htt
      rcases htt with ⟨rfl, rfl⟩
      simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
        not_or] at hnotP
      by_cases hx : x ∈ Aa
      · right
        refine ⟨?_, rfl⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Ac, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        simp only [Aa, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · norm_num
        · exact absurd rfl hnotP.1
        · exact absurd rfl hnotP.2
        · norm_num
      · left
        exact ⟨hx, rfl⟩
    exact measure_mono_null hsub (measure_union_null hnull_a hnull_c)
  have h_atom : ∀ x : ℝ, (x = -1 ∨ x = 1) → μ {(x, true, true)} = (1 / 8 : ℝ≥0∞) := by
    intro x hx
    have h_sum : μ (Prod.fst ⁻¹' {x} ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true}) = (1 / 8 : ℝ≥0∞) := by
      have h := congr_arg (fun m : Measure ℝ => m {x}) hQa
      rw [Measure.map_apply measurable_fst (MeasurableSet.singleton x),
        Measure.restrict_apply (measurable_fst (MeasurableSet.singleton x)),
        h12, Qa, qlaw_step4] at h
      simp only [Measure.smul_apply, Measure.add_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton x), smul_eq_mul, ← mul_assoc,
        half_mul_quarter] at h
      rcases hx with rfl | rfl <;>
        simp [show (-2 : ℝ) ≠ -1 by norm_num,
          show (-2 : ℝ) ≠ 1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num,
          show (1 : ℝ) ≠ -1 by norm_num, show (2 : ℝ) ≠ -1 by norm_num,
          show (2 : ℝ) ≠ 1 by norm_num] at h <;> simpa [one_div] using h
    have h_tf : μ {(x, true, false)} = 0 := by
      have h := congr_arg (fun m : Measure ℝ => m {x}) hQd
      rw [Measure.map_apply measurable_fst (MeasurableSet.singleton x),
        Measure.restrict_apply (measurable_fst (MeasurableSet.singleton x)),
        h12, Qd, qlaw_step4] at h
      simp only [Measure.smul_apply, Measure.add_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton x), smul_eq_mul] at h
      have hzero : μ (Prod.fst ⁻¹' {x} ∩ {ω : ℝ × Bool × Bool | ω.2.2 = false}) = 0 := by
        rcases hx with rfl | rfl <;>
          simp [show (-4 : ℝ) ≠ -1 by norm_num,
            show (-4 : ℝ) ≠ 1 by norm_num, show (-2 : ℝ) ≠ -1 by norm_num,
            show (-2 : ℝ) ≠ 1 by norm_num, show (2 : ℝ) ≠ -1 by norm_num,
            show (2 : ℝ) ≠ 1 by norm_num, show (4 : ℝ) ≠ -1 by norm_num,
            show (4 : ℝ) ≠ 1 by norm_num] at h <;> exact h
      refine measure_mono_null ?_ hzero
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      simp
    have hpart : Prod.fst ⁻¹' {x} ∩ {ω : ℝ × Bool × Bool | ω.2.1 = true} =
        {(x, true, true)} ∪ {(x, true, false)} := by
      ext ⟨y, b1, b2⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_union, Prod.mk.injEq]
      cases b1 <;> cases b2 <;> simp
    have hdisj : Disjoint ({(x, true, true)} : Set (ℝ × Bool × Bool)) {(x, true, false)} := by
      simp
    rw [hpart, measure_union hdisj (MeasurableSet.singleton _), h_tf, add_zero] at h_sum
    exact h_sum
  have h_neg1 : μ {(-1, true, true)} = (1 / 8 : ℝ≥0∞) := h_atom (-1) (Or.inl rfl)
  have h_pos1 : μ {(1, true, true)} = (1 / 8 : ℝ≥0∞) := h_atom 1 (Or.inr rfl)
  have h_restrict : μ.restrict S_tt =
      (1 / 8 : ℝ≥0∞) • Measure.dirac (-1, true, true) +
      (1 / 8 : ℝ≥0∞) • Measure.dirac (1, true, true) := by
    ext E hE
    rw [Measure.restrict_apply hE]
    have hE_eq : E ∩ S_tt = (E ∩ P) ∪ (E ∩ (S_tt \ P)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hP : ω ∈ P
        · exact Or.inl ⟨h1, hP⟩
        · exact Or.inr ⟨h1, h2, hP⟩
      · rintro (⟨h1, hP⟩ | ⟨h1, h2, _⟩)
        · refine ⟨h1, ?_⟩
          simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
          rcases hP with rfl | rfl <;> rfl
        · exact ⟨h1, h2⟩
    have h_drop : μ (E ∩ S_tt) = μ (E ∩ P) := by
      rw [hE_eq]
      apply le_antisymm
      · calc μ ((E ∩ P) ∪ (E ∩ (S_tt \ P)))
            ≤ μ (E ∩ P) + μ (E ∩ (S_tt \ P)) := measure_union_le _ _
          _ = μ (E ∩ P) + 0 := by rw [measure_mono_null Set.inter_subset_right hnull_diff]
          _ = μ (E ∩ P) := add_zero _
      · exact measure_mono Set.subset_union_left
    have hEP : E ∩ P = (E ∩ {(-1, true, true)}) ∪ (E ∩ {(1, true, true)}) := by
      ext ω
      simp only [P, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    have hdisj : Disjoint (E ∩ {(-1, true, true)}) (E ∩ {(1, true, true)}) := by
      rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      simp only [Set.mem_singleton_iff] at h1 h2
      rw [h1] at h2
      simp only [Prod.mk.injEq] at h2
      norm_num at h2
    rw [h_drop, hEP, measure_union hdisj (hE.inter (MeasurableSet.singleton _))]
    have h_pt : ∀ p : ℝ × Bool × Bool, μ (E ∩ {p}) = μ {p} * E.indicator 1 p := by
      intro p
      by_cases hp : p ∈ E
      · have : E ∩ {p} = {p} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hp)
        simp [this, hp]
      · have : E ∩ {p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hqE, hqp⟩ =>
          hp (by rwa [Set.mem_singleton_iff.mp hqp] at hqE)
        simp [this, hp]
    rw [h_pt (-1, true, true), h_pt (1, true, true), h_neg1, h_pos1]
    simp [Measure.dirac_apply' _ hE]
  unfold expXYZ
  have hfun : (fun ω : ℝ × Bool × Bool =>
      ω.1 * (if ω.2.1 then (1 : ℝ) else 0) * (if ω.2.2 then (1 : ℝ) else 0)) =
      S_tt.indicator Prod.fst := by
    ext ⟨x, b1, b2⟩
    cases b1 <;> cases b2 <;> simp [S_tt, Set.indicator]
  rw [hfun, integral_indicator hmeas_tt, h_restrict]
  have hint1 : Integrable (Prod.fst : ℝ × Bool × Bool → ℝ)
      ((1 / 8 : ℝ≥0∞) • Measure.dirac (-1, true, true)) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hint2 : Integrable (Prod.fst : ℝ × Bool × Bool → ℝ)
      ((1 / 8 : ℝ≥0∞) • Measure.dirac (1, true, true)) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

end Mo408526Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408526.main) := by
  intro hmain
  have hG := hmain 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    Mo408526Disproof.Qa Mo408526Disproof.Qb Mo408526Disproof.Qc Mo408526Disproof.Qd
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    Mo408526Disproof.monotone_Qa Mo408526Disproof.monotone_Qb
    Mo408526Disproof.monotone_Qc Mo408526Disproof.monotone_Qd
    Mo408526Disproof.intervalIntegrable_Qa Mo408526Disproof.intervalIntegrable_Qb
    Mo408526Disproof.intervalIntegrable_Qc Mo408526Disproof.intervalIntegrable_Qd
    ⟨Mo408526Disproof.μ0, Mo408526Disproof.isJoint_μ0⟩
  rcases hG.1 with ⟨μ, hμ, hval⟩
  rw [Mo408526Disproof.bound_eq, Mo408526Disproof.expXYZ_eq_zero hμ] at hval
  norm_num at hval
