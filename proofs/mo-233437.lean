import OMAStatements.S_mo_233437
import Mathlib

open MeasureTheory Set

namespace W288
open MeasureTheory Set

lemma halfL {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (hU : Measurable U) (hV : Measurable V) (lo hi k : ℝ) (hk : 0 ≤ k)
    (hlh : lo ≤ hi)
    (hb : ∀ᵐ ω ∂μ, U ω ∈ Icc lo hi ∧ V ω ∈ Icc lo hi)
    (h1 : ∀ t ∈ Ioc lo hi, μ.real {ω | U ω < t ∧ t ≤ V ω} ≤ k) :
    ∫⁻ ω, ENNReal.ofReal (V ω - U ω) ∂μ ≤ ENNReal.ofReal (k * (hi - lo)) := by
  set S : Set (Ω × ℝ) := {p | U p.1 < p.2 ∧ p.2 ≤ V p.1} with hSdef
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_lt (hU.comp measurable_fst) measurable_snd
    · exact measurableSet_le measurable_snd (hV.comp measurable_fst)
  have e1 : ∫⁻ ω, ENNReal.ofReal (V ω - U ω) ∂μ = (μ.prod volume) S := by
    rw [Measure.prod_apply hS]
    apply lintegral_congr
    intro ω
    rw [← Real.volume_Ioc]
    rfl
  rw [e1, Measure.prod_apply_symm hS]
  have hnull : μ {ω | ¬ (U ω ∈ Icc lo hi ∧ V ω ∈ Icc lo hi)} = 0 := ae_iff.mp hb
  calc ∫⁻ t, μ ((fun x => (x, t)) ⁻¹' S) ∂volume
      ≤ ∫⁻ t, (Ioc lo hi).indicator (fun _ => ENNReal.ofReal k) t ∂volume := by
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Ioc lo hi
        · rw [indicator_of_mem ht]
          show μ {ω | U ω < t ∧ t ≤ V ω} ≤ _
          rw [← ofReal_measureReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (h1 t ht)
        · rw [indicator_of_notMem ht]
          apply le_of_eq
          apply measure_mono_null _ hnull
          intro ω hω
          simp only [mem_preimage, hSdef, mem_ofPred_eq] at hω
          simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le]
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with ht | ht
          · left; left; linarith [hω.1]
          · right; right; linarith [hω.2]
    _ = ENNReal.ofReal (k * (hi - lo)) := by
        rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
          ENNReal.ofReal_mul hk]

lemma L {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (hU : Measurable U) (hV : Measurable V) (lo hi k : ℝ) (hk : 0 ≤ k)
    (hlh : lo ≤ hi)
    (hb : ∀ᵐ ω ∂μ, U ω ∈ Icc lo hi ∧ V ω ∈ Icc lo hi)
    (h1 : ∀ t ∈ Ioc lo hi, μ.real {ω | U ω < t ∧ t ≤ V ω} ≤ k)
    (h2 : ∀ t ∈ Ioc lo hi, μ.real {ω | V ω < t ∧ t ≤ U ω} ≤ k) :
    |(∫ ω, V ω ∂μ) - ∫ ω, U ω ∂μ| ≤ k * (hi - lo) := by
  have hb' : ∀ᵐ ω ∂μ, V ω ∈ Icc lo hi ∧ U ω ∈ Icc lo hi := hb.mono fun ω h => ⟨h.2, h.1⟩
  have A := halfL μ U V hU hV lo hi k hk hlh hb h1
  have B := halfL μ V U hV hU lo hi k hk hlh hb' h2
  have bnd : ∀ W : Ω → ℝ, Measurable W → (∀ᵐ ω ∂μ, W ω ∈ Icc lo hi) → Integrable W μ := by
    intro W hW hWb
    refine Integrable.of_bound hW.aestronglyMeasurable (|lo| + |hi|) ?_
    filter_upwards [hWb] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le lo, abs_nonneg hi, hω.1]
    · linarith [le_abs_self hi, abs_nonneg lo, hω.2]
  have iU := bnd U hU (hb.mono fun ω h => h.1)
  have iV := bnd V hV (hb.mono fun ω h => h.2)
  rw [← integral_sub iV iU, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f := fun ω => V ω - U ω) (iV.sub iU)]
  have hkk : 0 ≤ k * (hi - lo) := mul_nonneg hk (by linarith)
  have a1 := ENNReal.toReal_le_of_le_ofReal hkk A
  have b1 := ENNReal.toReal_le_of_le_ofReal hkk B
  rw [show (fun ω => ENNReal.ofReal (-(V ω - U ω))) = fun ω => ENNReal.ofReal (U ω - V ω) by
    funext ω; rw [neg_sub]]
  rw [abs_le]
  constructor
  · linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, ENNReal.ofReal (V ω - U ω) ∂μ)]
  · linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, ENNReal.ofReal (U ω - V ω) ∂μ)]


lemma bndI {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (lo hi : ℝ) (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc lo hi) :
    Integrable W μ := by
  refine Integrable.of_bound hW.aestronglyMeasurable (|lo| + |hi|) ?_
  filter_upwards [hWb] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le lo, abs_nonneg hi, hω.1]
  · linarith [le_abs_self hi, abs_nonneg lo, hω.2]

lemma meanB {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (hi : ℝ) (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 hi) :
    0 ≤ ∫ ω, W ω ∂μ ∧ ∫ ω, W ω ∂μ ≤ hi := by
  constructor
  · exact integral_nonneg_of_ae (hWb.mono fun ω h => h.1)
  · have := integral_mono_ae (bndI μ W hW 0 hi hWb) (integrable_const hi)
      (hWb.mono fun ω h => h.2)
    simpa using this

lemma transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (M k : ℝ) (φ : ℝ → ℝ) (lo hi : ℝ)
    (hφ : ∀ t ∈ Ioc lo hi, ∃ b ∈ Ioc 0 M, ∀ x ∈ Ioc 0 M, (φ x < t ↔ x < b))
    (hae : ∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M ∧ Y ω ∈ Ioc 0 M)
    (hyp : ∀ b ∈ Ioc 0 M,
      μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b} ∧
      μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) (hk : 0 ≤ k) :
    ∀ t ∈ Ioc lo hi, μ.real {ω | φ (X ω) < t ∧ t ≤ φ (Y ω)} ≤ k ∧
      μ.real {ω | φ (Y ω) < t ∧ t ≤ φ (X ω)} ≤ k := by
  intro t ht
  obtain ⟨b, hb, hbx⟩ := hφ t ht
  have key : ∀ x ∈ Ioc 0 M, (t ≤ φ x ↔ b ≤ x) := by
    intro x hx
    rw [← not_lt, ← not_lt, hbx x hx]
  have c1 : μ.real {ω | φ (X ω) < t ∧ t ≤ φ (Y ω)} = μ.real {ω | X ω < b ∧ b ≤ Y ω} := by
    apply measureReal_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hae] with ω hω
    show (φ (X ω) < t ∧ t ≤ φ (Y ω)) ↔ (X ω < b ∧ b ≤ Y ω)
    rw [hbx _ hω.1, key _ hω.2]
  have c2 : μ.real {ω | φ (Y ω) < t ∧ t ≤ φ (X ω)} = μ.real {ω | Y ω < b ∧ b ≤ X ω} := by
    apply measureReal_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hae] with ω hω
    show (φ (Y ω) < t ∧ t ≤ φ (X ω)) ↔ (Y ω < b ∧ b ≤ X ω)
    rw [hbx _ hω.2, key _ hω.1]
  rw [c1, c2]
  obtain ⟨d1, d2⟩ := hyp b hb
  constructor
  · calc _ ≤ _ := d1
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hk
      _ = k := mul_one k
  · calc _ ≤ _ := d2
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hk
      _ = k := mul_one k

end W288

open W288 in
theorem OMA.solution : type_of% @OMA.S_mo_233437.main := by
  intro Ω _ μ _ X Y M k hM hk0 hk1 hXm hYm hae hyp
  have hk : 0 ≤ k := hk0.le
  set f := OMA.S_mo_233437.logTransform with hfdef
  have fmeas : Measurable f := by
    rw [hfdef]; unfold OMA.S_mo_233437.logTransform
    exact Real.measurable_log.comp (measurable_const.add measurable_id)
  set fM := f M with hfM
  have hfMpos : 0 < fM := by
    rw [hfM, hfdef]; unfold OMA.S_mo_233437.logTransform
    exact Real.log_pos (by linarith)
  have frange : ∀ x ∈ Ioc 0 M, f x ∈ Icc 0 fM := by
    intro x hx
    rw [hfM, hfdef]; unfold OMA.S_mo_233437.logTransform
    exact ⟨Real.log_nonneg (by linarith [hx.1]),
      Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])⟩
  have finv : ∀ s ∈ Ioc 0 fM, Real.exp s - 1 ∈ Ioc 0 M ∧
      ∀ x ∈ Ioc 0 M, (f x < s ↔ x < Real.exp s - 1) := by
    intro s hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [Real.add_one_lt_exp hs.1.ne', hs.1]
    · have h2 := hs.2
      rw [hfM, hfdef] at h2; unfold OMA.S_mo_233437.logTransform at h2
      have := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by linarith)] at this
      linarith
    · intro x hx
      rw [hfdef]; unfold OMA.S_mo_233437.logTransform
      rw [Real.log_lt_iff_lt_exp (by linarith [hx.1])]
      constructor <;> intro h <;> linarith
  have hφ1 : ∀ t ∈ Ioc 0 fM, ∃ b ∈ Ioc 0 M, ∀ x ∈ Ioc 0 M, (f x < t ↔ x < b) :=
    fun t ht => ⟨_, (finv t ht).1, (finv t ht).2⟩
  have hφ2 : ∀ t ∈ Ioc 0 (fM ^ 2), ∃ b ∈ Ioc 0 M, ∀ x ∈ Ioc 0 M,
      ((fun y => f y ^ 2) x < t ↔ x < b) := by
    intro t ht
    have hs : Real.sqrt t ∈ Ioc 0 fM := by
      refine ⟨Real.sqrt_pos.mpr ht.1, ?_⟩
      calc Real.sqrt t ≤ Real.sqrt (fM ^ 2) := Real.sqrt_le_sqrt ht.2
        _ = fM := Real.sqrt_sq hfMpos.le
    refine ⟨_, (finv _ hs).1, ?_⟩
    intro x hx
    rw [← (finv _ hs).2 x hx]
    exact (Real.lt_sqrt (frange x hx).1).symm
  have hb1 : ∀ᵐ ω ∂μ, f (X ω) ∈ Icc 0 fM ∧ f (Y ω) ∈ Icc 0 fM :=
    hae.mono fun ω h => ⟨frange _ h.1, frange _ h.2⟩
  have hb2 : ∀ᵐ ω ∂μ, f (X ω) ^ 2 ∈ Icc 0 (fM ^ 2) ∧ f (Y ω) ^ 2 ∈ Icc 0 (fM ^ 2) := by
    filter_upwards [hb1] with ω h
    exact ⟨⟨sq_nonneg _, pow_le_pow_left₀ h.1.1 h.1.2 2⟩,
      ⟨sq_nonneg _, pow_le_pow_left₀ h.2.1 h.2.2 2⟩⟩
  have T1 := transfer μ X Y M k f 0 fM hφ1 hae hyp hk
  have T2 := transfer μ X Y M k (fun y => f y ^ 2) 0 (fM ^ 2) hφ2 hae hyp hk
  have mU : Measurable fun ω => f (X ω) := fmeas.comp hXm
  have mV : Measurable fun ω => f (Y ω) := fmeas.comp hYm
  have L1 := L μ (fun ω => f (X ω)) (fun ω => f (Y ω)) mU mV 0 fM k hk hfMpos.le hb1
    (fun t ht => (T1 t ht).1) (fun t ht => (T1 t ht).2)
  have L2 := L μ (fun ω => f (X ω) ^ 2) (fun ω => f (Y ω) ^ 2) (mU.pow_const 2) (mV.pow_const 2)
    0 (fM ^ 2) k hk (sq_nonneg _) hb2
    (fun t ht => (T2 t ht).1) (fun t ht => (T2 t ht).2)
  have B0 := meanB μ _ mU fM (hb1.mono fun ω h => h.1)
  have B1 := meanB μ _ mV fM (hb1.mono fun ω h => h.2)
  refine ⟨?_, ?_⟩
  · simpa using L1
  · unfold OMA.S_mo_233437.variance
    simp only [Function.comp_apply]
    set A1 := ∫ ω, f (Y ω) ^ 2 ∂μ
    set A0 := ∫ ω, f (X ω) ^ 2 ∂μ
    set m1 := ∫ ω, f (Y ω) ∂μ
    set m0 := ∫ ω, f (X ω) ∂μ
    rw [sub_zero] at L1 L2
    rw [abs_le] at L1 L2 ⊢
    obtain ⟨l1, l1'⟩ := L1
    obtain ⟨l2, l2'⟩ := L2
    obtain ⟨p0, q0⟩ := B0
    obtain ⟨p1, q1⟩ := B1
    have e : m1 ^ 2 - m0 ^ 2 = (m1 - m0) * (m1 + m0) := by ring
    have u1 : (m1 - m0) * (m1 + m0) ≤ k * fM * (2 * fM) := by
      nlinarith [mul_le_mul_of_nonneg_right l1' (by linarith : (0:ℝ) ≤ m1 + m0)]
    have u2 : -(k * fM * (2 * fM)) ≤ (m1 - m0) * (m1 + m0) := by
      nlinarith [mul_le_mul_of_nonneg_right l1 (by linarith : (0:ℝ) ≤ m1 + m0)]
    constructor <;> nlinarith
