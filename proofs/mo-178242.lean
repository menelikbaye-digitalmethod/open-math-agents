import OMAStatements.S_mo_178242
import Mathlib

namespace MO178242

open MeasureTheory

noncomputable def Y (μ σ t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 + t ^ 2)) • Measure.dirac (μ - σ * t) +
    ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) • Measure.dirac (μ + σ / t)

lemma Y_integral (μ σ t : ℝ) (f : ℝ → ℝ) :
    Integrable f (Y μ σ t) ∧ ∫ x, f x ∂(Y μ σ t) =
      1 / (1 + t ^ 2) * f (μ - σ * t) + t ^ 2 / (1 + t ^ 2) * f (μ + σ / t) := by
  have h1 : Integrable f (ENNReal.ofReal (1 / (1 + t ^ 2)) • Measure.dirac (μ - σ * t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) • Measure.dirac (μ + σ / t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨h1.add_measure h2, ?_⟩
  unfold Y
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  simp [smul_eq_mul]

lemma Y_mem (μ σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) (hta : σ * t < μ) :
    IsProbabilityMeasure (Y μ σ t) ∧ Y μ σ t (Set.Iic 0) = 0 ∧
      Integrable (fun x => x) (Y μ σ t) ∧ Integrable (fun x => x ^ 2) (Y μ σ t) ∧
      ∫ x, x ∂(Y μ σ t) = μ ∧ ∫ x, (x - μ) ^ 2 ∂(Y μ σ t) = σ ^ 2 := by
  have hst : 0 < σ * t := mul_pos hσ ht
  have hb : 0 < μ + σ / t := by have : 0 < σ / t := div_pos hσ ht; linarith
  refine ⟨⟨?_⟩, ?_, (Y_integral μ σ t _).1, (Y_integral μ σ t _).1, ?_, ?_⟩
  · unfold Y
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show 1 / (1 + t ^ 2) + t ^ 2 / (1 + t ^ 2) = 1 by field_simp]
    simp
  · unfold Y
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    rw [Set.indicator_of_notMem (by simp; linarith), Set.indicator_of_notMem (by simp; linarith)]
    simp
  · rw [(Y_integral μ σ t _).2]
    field_simp
    ring
  · rw [(Y_integral μ σ t _).2]
    field_simp
    ring

lemma Y_Iic (μ σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    ENNReal.ofReal (1 / (1 + t ^ 2)) ≤ Y μ σ t (Set.Iic μ) := by
  unfold Y
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (by
    simp only [Set.mem_Iic]; nlinarith)]
  simp

lemma m_lt (μ σ : ℝ) (hσ : 0 < σ) (m : Measure ℝ) (hp : IsProbabilityMeasure m)
    (hi : Integrable (fun x => x) m) (hμ : ∫ x, x ∂m = μ)
    (hv : ∫ x, (x - μ) ^ 2 ∂m = σ ^ 2) : m (Set.Iic μ) < 1 := by
  by_contra h
  push_neg at h
  have h1 : m (Set.Iic μ) = 1 := le_antisymm prob_le_one h
  have hc : m (Set.Iic μ)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Iic).2 h1
  have hae : ∀ᵐ x ∂m, x ≤ μ := by
    rw [ae_iff]
    convert hc using 2
    ext x; simp
  have hnn : 0 ≤ᵐ[m] (fun x => μ - x) := hae.mono fun x hx => by simp only [Pi.zero_apply]; linarith
  have hint : Integrable (fun x => μ - x) m := (integrable_const μ).sub hi
  have hz : ∫ x, (μ - x) ∂m = 0 := by
    rw [integral_sub (integrable_const μ) hi, integral_const, hμ]
    simp
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hz
  have : ∫ x, (x - μ) ^ 2 ∂m = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hae0] with x hx
      simp only [Pi.zero_apply] at hx
      have : x - μ = 0 := by linarith
      simp [this]
  rw [hv] at this
  have : 0 < σ ^ 2 := by positivity
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_178242.main) := by
  intro h
  obtain ⟨m, ⟨hp, -, hi, -, hμ, hv⟩, hmin⟩ := h 1 1 one_pos one_pos
  have hlt := m_lt 1 1 one_pos m hp hi hμ hv
  set q := m (Set.Iic 1)
  have hq : q ≠ ⊤ := ne_top_of_lt hlt
  set r := q.toReal
  have hr1 : r < 1 := by
    have := ENNReal.toReal_lt_toReal hq ENNReal.one_ne_top |>.2 hlt
    simpa using this
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  set t : ℝ := min (1 / 2) ((1 - r) / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
  have hmem := Y_mem 1 1 t one_pos ht0 (by linarith)
  have hle := hmin (Y 1 1 t) hmem 1
  have hY := Y_Iic 1 1 t one_pos ht0
  have key : r < 1 / (1 + t ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have : q < ENNReal.ofReal (1 / (1 + t ^ 2)) := by
    rw [← ENNReal.ofReal_toReal hq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 key
  exact absurd (lt_of_lt_of_le this (hY.trans hle)) (lt_irrefl _)

end MO178242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178242.main) := MO178242.disproof
