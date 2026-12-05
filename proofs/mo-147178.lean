import OMAStatements.S_mo_147178
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of mo-147178: Size of KL-divergence neighbourhoods

We establish both parts of the statement via the closed-form formula
for `InformationTheory.klDiv` on Bernoulli measures `bernMeasure p` over `Bool`.
-/

namespace OMA.P147178

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

noncomputable def klBern (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

lemma bernMeasure_apply_true (p : ℝ) :
    OMA.S_mo_147178.bernMeasure p {true} = ENNReal.ofReal p := by
  simp [OMA.S_mo_147178.bernMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

lemma bernMeasure_apply_false (p : ℝ) :
    OMA.S_mo_147178.bernMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [OMA.S_mo_147178.bernMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

instance instIsFiniteMeasureBernMeasure (p : ℝ) :
    IsFiniteMeasure (OMA.S_mo_147178.bernMeasure p) :=
  ⟨by simp [OMA.S_mo_147178.bernMeasure]⟩

lemma klDiv_bernMeasure_eq {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    klDiv (OMA.S_mo_147178.bernMeasure p) (OMA.S_mo_147178.bernMeasure q) =
      ENNReal.ofReal (klBern p q) := by
  let μ := OMA.S_mo_147178.bernMeasure p
  let ν := OMA.S_mo_147178.bernMeasure q
  let f : Bool → ℝ≥0∞ := fun b =>
    if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q))
  have hq0' : 0 ≤ q := hq0.le
  have hq1' : q ≤ 1 := hq1.le
  have hwd : ν.withDensity f = μ := by
    refine Measure.ext_iff_singleton.mpr fun b => ?_
    rw [withDensity_apply f (measurableSet_singleton b), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte, μ, ν]
      rw [bernMeasure_apply_false p, bernMeasure_apply_false q]
      rw [← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hp1) (sub_pos.mpr hq1).le)]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hq1.ne')]
    · simp only [f, ↓reduceIte, μ, ν]
      rw [bernMeasure_apply_true p, bernMeasure_apply_true q]
      rw [← ENNReal.ofReal_mul (div_nonneg hp0 hq0')]
      rw [div_mul_cancel₀ _ hq0.ne']
  have hac : μ ≪ ν := hwd ▸ withDensity_absolutelyContinuous ν f
  have hrn : μ.rnDeriv ν =ᵐ[ν] f := by
    rw [← hwd]
    exact Measure.rnDeriv_withDensity ν Measurable.of_discrete
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν =
      ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  rw [hcongr, lintegral_fintype]
  simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true]
  have hpq : 0 ≤ p / q := div_nonneg hp0 hq0'
  have h1pq : 0 ≤ (1 - p) / (1 - q) := div_nonneg (sub_nonneg.mpr hp1) (sub_pos.mpr hq1).le
  rw [ENNReal.toReal_ofReal hpq, ENNReal.toReal_ofReal h1pq]
  rw [show ν {true} = ENNReal.ofReal q from bernMeasure_apply_true q]
  rw [show ν {false} = ENNReal.ofReal (1 - q) from bernMeasure_apply_false q]
  rw [← ENNReal.ofReal_mul (klFun_nonneg hpq), ← ENNReal.ofReal_mul (klFun_nonneg h1pq)]
  rw [← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg hpq) hq0')
    (mul_nonneg (klFun_nonneg h1pq) (sub_nonneg.mpr hq1'))]
  congr 1
  unfold klFun klBern
  have hq_ne : q ≠ 0 := hq0.ne'
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp
  ring

lemma not_mem_Q_nbhd_zero {p' α : ℝ} (hp' : 0 < p') :
    (0 : ℝ) ∉ OMA.S_mo_147178.Q_nbhd p' α := by
  intro hmem
  have hlt := hmem.2
  have hnotac : ¬ OMA.S_mo_147178.bernMeasure p' ≪ OMA.S_mo_147178.bernMeasure 0 := by
    intro hac
    have h0 : OMA.S_mo_147178.bernMeasure 0 {true} = 0 := by
      rw [bernMeasure_apply_true 0, ENNReal.ofReal_zero]
    have hp0 := hac h0
    rw [bernMeasure_apply_true p'] at hp0
    exact (ENNReal.ofReal_pos.mpr hp').ne' hp0
  rw [klDiv_of_not_ac hnotac] at hlt
  exact not_top_lt hlt

lemma not_mem_Q_nbhd_one {p' α : ℝ} (hp' : p' < 1) :
    (1 : ℝ) ∉ OMA.S_mo_147178.Q_nbhd p' α := by
  intro hmem
  have hlt := hmem.2
  have hnotac : ¬ OMA.S_mo_147178.bernMeasure p' ≪ OMA.S_mo_147178.bernMeasure 1 := by
    intro hac
    have h0 : OMA.S_mo_147178.bernMeasure 1 {false} = 0 := by
      rw [bernMeasure_apply_false 1, sub_self, ENNReal.ofReal_zero]
    have hp0 := hac h0
    rw [bernMeasure_apply_false p'] at hp0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp')).ne' hp0
  rw [klDiv_of_not_ac hnotac] at hlt
  exact not_top_lt hlt

lemma log_lt_half_sub_inv {u : ℝ} (hu : 1 < u) :
    Real.log u < (u - u⁻¹) / 2 := by
  let h : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hcont : ContinuousOn h (Set.Ici 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [show (1 : ℝ) ≤ t from ht]
    fun_prop (disch := exact ht0)
  have hderiv : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv h t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := by linarith [show (1 : ℝ) < t from ht]
    have hd : HasDerivAt h ((1 - t⁻¹) ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2) ((1 - -(t ^ 2)⁻¹) / 2) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2
      have h2 : HasDerivAt Real.log t⁻¹ t := hasDerivAt_log ht0
      refine (h1.sub h2).congr_deriv ?_
      rw [← inv_pow]
      ring
    rw [hd.deriv]
    have ht1 : 1 - t⁻¹ ≠ 0 := by
      intro heq
      have hinv : t⁻¹ = 1 := by linarith
      have : t = 1 := by simpa using congrArg Inv.inv hinv
      linarith [show (1 : ℝ) < t from ht]
    positivity
  have hmono : StrictMonoOn h (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hcont hderiv
  have hlt := hmono (Set.self_mem_Ici) hu.le hu
  simp only [h, inv_one, sub_self, zero_div, Real.log_one] at hlt
  linarith

lemma klBern_half_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    klBern (1 / 2) x = -(1 / 2) * Real.log (4 * x * (1 - x)) := by
  unfold klBern
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, show (1 / 2 : ℝ) / x = (2 * x)⁻¹ by ring,
    show (1 / 2 : ℝ) / (1 - x) = (2 * (1 - x))⁻¹ by field_simp,
    Real.log_inv, Real.log_inv]
  have h2x : 0 < 2 * x := by positivity
  have h21x : 0 < 2 * (1 - x) := by linarith
  have hlog : Real.log (4 * x * (1 - x)) = Real.log (2 * x) + Real.log (2 * (1 - x)) := by
    rw [show 4 * x * (1 - x) = (2 * x) * (2 * (1 - x)) by ring]
    exact Real.log_mul h2x.ne' h21x.ne'
  rw [hlog]
  ring

lemma klBern_symm_half {x : ℝ} :
    klBern (1 - x) (1 / 2) = klBern x (1 / 2) ∧
      klBern (1 / 2) (1 - x) = klBern (1 / 2) x := by
  unfold klBern
  constructor <;> ring_nf

lemma klBern_lt_symm_of_Ioo_half {x : ℝ} (hx0 : 1 / 2 < x) (hx1 : x < 1) :
    klBern x (1 / 2) < klBern (1 / 2) x := by
  let f : ℝ → ℝ := fun t => -(t + 1 / 2) * Real.log (2 * t) - (3 / 2 - t) * Real.log (2 * (1 - t))
  have hf_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = klBern (1 / 2) t - klBern t (1 / 2) := by
    intro t ht
    rw [klBern_half_eq ht.1 ht.2]
    unfold klBern
    have h2t : 0 < 2 * t := by linarith [ht.1]
    have h21t : 0 < 2 * (1 - t) := by linarith [ht.2]
    rw [show t / (1 / 2 : ℝ) = 2 * t by ring,
      show (1 - t) / (1 - (1 / 2 : ℝ)) = 2 * (1 - t) by ring,
      show 4 * t * (1 - t) = (2 * t) * (2 * (1 - t)) by ring,
      Real.log_mul h2t.ne' h21t.ne']
    dsimp only [f]
    ring
  have hcont : ContinuousOn f (Set.Ico (1 / 2) 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h2t : 2 * t ≠ 0 := by linarith [ht.1]
    have h21t : 2 * (1 - t) ≠ 0 := by linarith [ht.2]
    dsimp only [f]
    fun_prop (disch := first | exact h2t | exact h21t)
  have hderiv : ∀ t ∈ interior (Set.Ico (1 / 2 : ℝ) 1), 0 < deriv f t := by
    intro t ht
    rw [interior_Ico] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1t0 : 0 < 1 - t := by linarith [ht.2]
    have h2t : 2 * t ≠ 0 := by positivity
    have h21t : 2 * (1 - t) ≠ 0 := by positivity
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log (2 * s)) ((0 * t + 2 * 1) / (2 * t)) t :=
      ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).log h2t
    have hd1 : HasDerivAt (fun s : ℝ => -(s + 1 / 2) * Real.log (2 * s))
        (-1 * Real.log (2 * t) + -(t + 1 / 2) * ((0 * t + 2 * 1) / (2 * t))) t :=
      ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).neg.mul hlog1
    have hlog2d : HasDerivAt (fun s : ℝ => Real.log (2 * (1 - s)))
        ((0 * (1 - t) + 2 * (0 - 1)) / (2 * (1 - t))) t :=
      ((hasDerivAt_const t (2 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).log
        h21t
    have hd2 : HasDerivAt (fun s : ℝ => (3 / 2 - s) * Real.log (2 * (1 - s)))
        ((0 - 1) * Real.log (2 * (1 - t)) +
          (3 / 2 - t) * ((0 * (1 - t) + 2 * (0 - 1)) / (2 * (1 - t)))) t :=
      ((hasDerivAt_const t (3 / 2 : ℝ)).sub (hasDerivAt_id t)).mul hlog2d
    have hd : HasDerivAt f
        ((-1 * Real.log (2 * t) + -(t + 1 / 2) * ((0 * t + 2 * 1) / (2 * t))) -
          ((0 - 1) * Real.log (2 * (1 - t)) +
            (3 / 2 - t) * ((0 * (1 - t) + 2 * (0 - 1)) / (2 * (1 - t))))) t :=
      hd1.sub hd2
    rw [hd.deriv]
    have hu : 1 < t / (1 - t) := (one_lt_div h1t0).mpr (by linarith [ht.1])
    have hlog := log_lt_half_sub_inv hu
    rw [Real.log_div ht0.ne' h1t0.ne'] at hlog
    have hlog2 : Real.log (2 * t) - Real.log (2 * (1 - t)) = Real.log t - Real.log (1 - t) := by
      rw [Real.log_mul (by norm_num) ht0.ne', Real.log_mul (by norm_num) h1t0.ne']
      ring
    have halg : (-1 * Real.log (2 * t) + -(t + 1 / 2) * ((0 * t + 2 * 1) / (2 * t))) -
          ((0 - 1) * Real.log (2 * (1 - t)) +
            (3 / 2 - t) * ((0 * (1 - t) + 2 * (0 - 1)) / (2 * (1 - t)))) =
        (t / (1 - t) - (t / (1 - t))⁻¹) / 2 - (Real.log t - Real.log (1 - t)) := by
      rw [← hlog2]
      field_simp
      ring
    linarith
  have hmono : StrictMonoOn f (Set.Ico (1 / 2) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico (1 / 2) 1) hcont hderiv
  have hlt := hmono (Set.left_mem_Ico.mpr (by norm_num)) ⟨hx0.le, hx1⟩ hx0
  have hfhalf : f (1 / 2) = 0 := by
    simp only [f]
    norm_num
  rw [hfhalf, hf_eq x ⟨by linarith, hx1⟩] at hlt
  linarith

lemma klBern_lt_symm_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hxne : x ≠ 1 / 2) :
    klBern x (1 / 2) < klBern (1 / 2) x := by
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · have h := klBern_lt_symm_of_Ioo_half (x := 1 - x) (by linarith) (by linarith)
    rw [klBern_symm_half.1, klBern_symm_half.2] at h
    exact h
  · exact klBern_lt_symm_of_Ioo_half hgt hx1

lemma part1 (α : ℝ) (hα : 0 < α) :
    volume (OMA.S_mo_147178.Q_nbhd (1 / 2) α) < volume (OMA.S_mo_147178.P_nbhd (1 / 2) α) := by
  have hQ_sub_Ioo : OMA.S_mo_147178.Q_nbhd (1 / 2) α ⊆ Set.Ioo 0 1 := by
    intro q hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact not_mem_Q_nbhd_zero (by norm_num) hq
    have hq1 : q ≠ 1 := by
      rintro rfl
      exact not_mem_Q_nbhd_one (by norm_num) hq
    exact ⟨lt_of_le_of_ne hq.1.1 hq0.symm, lt_of_le_of_ne hq.1.2 hq1⟩
  have hQ_sub_P : OMA.S_mo_147178.Q_nbhd (1 / 2) α ⊆ OMA.S_mo_147178.P_nbhd (1 / 2) α := by
    intro q hq
    have hqIoo := hQ_sub_Ioo hq
    refine ⟨hq.1, ?_⟩
    rw [klDiv_bernMeasure_eq hq.1.1 hq.1.2 (by norm_num) (by norm_num)]
    have hkl := hq.2
    rw [klDiv_bernMeasure_eq (by norm_num) (by norm_num) hqIoo.1 hqIoo.2,
      ENNReal.ofReal_lt_ofReal_iff hα] at hkl
    rw [ENNReal.ofReal_lt_ofReal_iff hα]
    by_cases hqhalf : q = 1 / 2
    · subst hqhalf
      unfold klBern
      norm_num
      exact hα
    · exact (klBern_lt_symm_of_Ioo hqIoo.1 hqIoo.2 hqhalf).trans hkl
  let x₁ : ℝ := 1 - (1 / 4) * Real.exp (-2 * (α + 1))
  have hexp_pos : 0 < Real.exp (-2 * (α + 1)) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * (α + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx₁_half : 1 / 2 < x₁ := by dsimp [x₁]; linarith
  have hx₁_one : x₁ < 1 := by dsimp [x₁]; linarith
  have hx₁_val : α < klBern (1 / 2) x₁ := by
    rw [klBern_half_eq (by linarith) hx₁_one]
    have h4x : 4 * x₁ * (1 - x₁) = x₁ * Real.exp (-2 * (α + 1)) := by
      dsimp [x₁]; ring
    have h4x_pos : 0 < 4 * x₁ * (1 - x₁) := by positivity [hx₁_one]
    have h4x_lt : 4 * x₁ * (1 - x₁) < Real.exp (-2 * (α + 1)) := by
      rw [h4x]
      nlinarith
    have hlog_lt : Real.log (4 * x₁ * (1 - x₁)) < -2 * (α + 1) := by
      have := Real.log_lt_log h4x_pos h4x_lt
      rwa [Real.log_exp] at this
    linarith
  have hcont_g : ContinuousOn (fun x => klBern (1 / 2) x) (Set.Icc (1 / 2) x₁) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2, hx₁_one]
    unfold klBern
    have h1 : (1 / 2 : ℝ) / x ≠ 0 := div_ne_zero (by norm_num) hx0.ne'
    have h2 : (1 - (1 / 2 : ℝ)) / (1 - x) ≠ 0 := div_ne_zero (by norm_num) (sub_pos.mpr hx1).ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    fun_prop (disch := first | exact h1 | exact h2 | exact hx_ne | exact h1x_ne)
  have hkl_half : klBern (1 / 2) (1 / 2) = 0 := by
    unfold klBern
    norm_num
  have hIVT := intermediate_value_Icc hx₁_half.le hcont_g
    ⟨by linarith [hkl_half], hx₁_val.le⟩
  rcases hIVT with ⟨c, hc_mem, hc_eq⟩
  dsimp only at hc_eq
  have hc_half : 1 / 2 < c := by
    refine lt_of_le_of_ne hc_mem.1 ?_
    intro heq
    rw [← heq, hkl_half] at hc_eq
    linarith
  have hc_one : c < 1 := lt_of_le_of_lt hc_mem.2 hx₁_one
  have hc_P : klBern c (1 / 2) < α := by
    rw [← hc_eq]
    exact klBern_lt_symm_of_Ioo (by linarith) hc_one hc_half.ne'
  have hcont_P : ContinuousAt (fun p => klBern p (1 / 2)) c := by
    unfold klBern
    have h1 : c / (1 / 2 : ℝ) ≠ 0 := div_ne_zero (by linarith) (by norm_num)
    have h2 : (1 - c) / (1 - (1 / 2 : ℝ)) ≠ 0 :=
      div_ne_zero (sub_pos.mpr hc_one).ne' (by norm_num)
    fun_prop (disch := first | exact h1 | exact h2)
  have hnhds : ∀ᶠ x in nhds c, klBern x (1 / 2) < α :=
    hcont_P.eventually (gt_mem_nhds hc_P)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) ((1 - c) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let U : Set ℝ := Set.Ioo c (c + δ)
  have hU_sub_P : U ⊆ OMA.S_mo_147178.P_nbhd (1 / 2) α := by
    intro x hx
    have hx_dist : dist x c < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have hδε : δ ≤ ε / 2 := min_le_left _ _
      linarith [hx.2]
    have hx_lt1 : x < 1 := by
      have hδc : δ ≤ (1 - c) / 2 := min_le_right _ _
      linarith [hx.2]
    refine ⟨⟨by linarith [hx.1], hx_lt1.le⟩, ?_⟩
    rw [klDiv_bernMeasure_eq (by linarith [hx.1]) hx_lt1.le (by norm_num) (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff hα]
    exact hball hx_dist
  have hU_disj_Q : Disjoint (OMA.S_mo_147178.Q_nbhd (1 / 2) α) U := by
    rw [Set.disjoint_left]
    intro x hxQ hxU
    have hxIoo := hQ_sub_Ioo hxQ
    have hkl := hxQ.2
    rw [klDiv_bernMeasure_eq (by norm_num) (by norm_num) hxIoo.1 hxIoo.2,
      ENNReal.ofReal_lt_ofReal_iff hα] at hkl
    have h4_lt : 4 * x * (1 - x) < 4 * c * (1 - c) := by
      have hc1 : 4 * c * (1 - c) - 4 * x * (1 - x) = 4 * (x - c) * (c + x - 1) := by ring
      have hpos : 0 < 4 * (x - c) * (c + x - 1) := by
        have hxc : 0 < x - c := sub_pos.mpr hxU.1
        have hcx : 0 < c + x - 1 := by linarith [hc_half, hxU.1]
        positivity
      linarith
    have h4x_pos : 0 < 4 * x * (1 - x) := by positivity [hxIoo.1, hxIoo.2]
    have hg_gt : α < klBern (1 / 2) x := by
      rw [← hc_eq, klBern_half_eq (by linarith) hc_one, klBern_half_eq hxIoo.1 hxIoo.2]
      have hlog := Real.log_lt_log h4x_pos h4_lt
      linarith
    linarith
  have hQ_sub_diff :
      OMA.S_mo_147178.Q_nbhd (1 / 2) α ⊆ OMA.S_mo_147178.P_nbhd (1 / 2) α \ U :=
    Set.subset_sdiff.mpr ⟨hQ_sub_P, hU_disj_Q⟩
  have hPU : OMA.S_mo_147178.P_nbhd (1 / 2) α ∩ U = U := Set.inter_eq_right.mpr hU_sub_P
  have hadd :
      volume U + volume (OMA.S_mo_147178.P_nbhd (1 / 2) α \ U) =
        volume (OMA.S_mo_147178.P_nbhd (1 / 2) α) := by
    have h := measure_inter_add_sdiff (OMA.S_mo_147178.P_nbhd (1 / 2) α)
      (μ := volume) (measurableSet_Ioo : MeasurableSet U)
    rwa [hPU] at h
  have hfin : volume (OMA.S_mo_147178.P_nbhd (1 / 2) α \ U) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.sdiff_subset.trans fun _ hx => hx.1))
    simp [Real.volume_Icc]
  have hU_pos : 0 < volume U := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hlt_add :
      volume (OMA.S_mo_147178.P_nbhd (1 / 2) α \ U) <
        volume U + volume (OMA.S_mo_147178.P_nbhd (1 / 2) α \ U) := by
    simpa using (ENNReal.add_lt_add_iff_right hfin).mpr hU_pos
  exact (measure_mono hQ_sub_diff).trans_lt (hlt_add.trans_eq hadd)

lemma part2 :
    ∃ p' ∈ Set.Ioo (0 : ℝ) 1, ∃ α : ℝ, 0 < α ∧
      volume (OMA.S_mo_147178.P_nbhd p' α) < volume (OMA.S_mo_147178.Q_nbhd p' α) := by
  refine ⟨1 / 100, by norm_num, 1, by norm_num, ?_⟩
  have hQ_sup : Set.Icc (1 / 100 : ℝ) (1 / 2) ⊆ OMA.S_mo_147178.Q_nbhd (1 / 100) 1 := by
    intro q hq
    have hq0 : 0 < q := by linarith [hq.1]
    have hq1 : q < 1 := by linarith [hq.2]
    refine ⟨⟨hq0.le, hq1.le⟩, ?_⟩
    rw [klDiv_bernMeasure_eq (by norm_num) (by norm_num) hq0 hq1,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    unfold klBern
    have hterm1 : Real.log ((1 / 100 : ℝ) / q) ≤ 0 :=
      Real.log_nonpos (div_nonneg (by norm_num) hq0.le) ((div_le_one hq0).mpr hq.1)
    have hratio : (1 - (1 / 100 : ℝ)) / (1 - q) ≤ 2 := by
      rw [div_le_iff₀ (sub_pos.mpr hq1)]
      linarith [hq.2]
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have hterm2 : Real.log ((1 - (1 / 100 : ℝ)) / (1 - q)) < 1 :=
      (Real.log_le_log (div_pos (by norm_num) (sub_pos.mpr hq1)) hratio).trans_lt hlog2
    nlinarith
  have hP_sub : OMA.S_mo_147178.P_nbhd (1 / 100) 1 ⊆ Set.Icc (0 : ℝ) (2 / 5) := by
    intro p hp
    refine ⟨hp.1.1, ?_⟩
    by_contra hp_gt
    push Not at hp_gt
    have hkl := hp.2
    rw [klDiv_bernMeasure_eq hp.1.1 hp.1.2 (by norm_num) (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hkl
    have hlog40 : (7 / 2 : ℝ) < Real.log 40 := by
      have hexp7 : Real.exp 7 < (40 : ℝ) ^ 2 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        calc
          (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 := by gcongr
          _ < (40 : ℝ) ^ 2 := by norm_num
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp7
      rw [Real.log_exp, Real.log_pow] at hlog
      norm_num at hlog
      linarith
    have h100p : (40 : ℝ) ≤ p / (1 / 100) := by linarith
    have hterm1 : p * (7 / 2) < p * Real.log (p / (1 / 100)) := by
      have hp_pos : 0 < p := by linarith
      have hlog_ge : (7 / 2 : ℝ) < Real.log (p / (1 / 100)) :=
        hlog40.trans_le (Real.log_le_log (by norm_num) h100p)
      exact mul_lt_mul_of_pos_left hlog_ge hp_pos
    have hu_nonneg : 0 ≤ (1 - p) / (1 - (1 / 100 : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hp.1.2) (by norm_num)
    have hklfun := klFun_nonneg hu_nonneg
    unfold klFun at hklfun
    have hterm2 : 1 / 100 - p ≤ (1 - p) * Real.log ((1 - p) / (1 - (1 / 100 : ℝ))) := by
      have hmul := mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / 100 by norm_num) hklfun
      have halg : (1 - (1 / 100 : ℝ)) * (((1 - p) / (1 - 1 / 100)) *
          Real.log ((1 - p) / (1 - 1 / 100)) + 1 - (1 - p) / (1 - 1 / 100)) =
          (1 - p) * Real.log ((1 - p) / (1 - 1 / 100)) - (1 / 100 - p) := by
        ring
      linarith
    have hsum : 1 < klBern p (1 / 100) := by
      unfold klBern
      linarith
    linarith
  calc
    volume (OMA.S_mo_147178.P_nbhd (1 / 100) 1)
        ≤ volume (Set.Icc (0 : ℝ) (2 / 5)) := measure_mono hP_sub
    _ = ENNReal.ofReal (2 / 5) := by rw [Real.volume_Icc]; norm_num
    _ < ENNReal.ofReal (49 / 100) :=
      ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    _ = volume (Set.Icc (1 / 100 : ℝ) (1 / 2)) := by rw [Real.volume_Icc]; norm_num
    _ ≤ volume (OMA.S_mo_147178.Q_nbhd (1 / 100) 1) := measure_mono hQ_sup

end OMA.P147178

theorem OMA.solution : type_of% @OMA.S_mo_147178.main :=
  ⟨OMA.P147178.part1, OMA.P147178.part2⟩
