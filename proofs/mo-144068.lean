import OMAStatements.S_mo_144068
import Mathlib

namespace MO144068

open MeasureTheory Filter Topology

noncomputable def q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) ^ 2

lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

lemma q_lt (n : ℕ) : q n < 1 / 2 := by
  unfold q
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

noncomputable def L (n : ℕ) : ℝ := (1 + q n) / (2 * q n)

lemma L_gt (n : ℕ) : 1 < L n := by
  have := q_pos n
  have := q_lt n
  unfold L
  rw [lt_div_iff₀ (by positivity)]
  linarith

noncomputable def ν (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - q n) • Measure.dirac (1 / 2) + ENNReal.ofReal (q n) • Measure.dirac (L n)

lemma ν_integral (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (ν n) ∧ ∫ x, f x ∂(ν n) = (1 - q n) * f (1 / 2) + q n * f (L n) := by
  have hq := q_pos n
  have hq1 := q_lt n
  have h1 : Integrable f (ENNReal.ofReal (1 - q n) • Measure.dirac (1 / 2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (q n) • Measure.dirac (L n)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨h1.add_measure h2, ?_⟩
  unfold ν
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hq.le]
  simp [smul_eq_mul]

lemma ν_prob (n : ℕ) : IsProbabilityMeasure (ν n) := by
  have hq := q_pos n
  have hq1 := q_lt n
  constructor
  unfold ν
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hq.le]
  simp

lemma ν_Iic0 (n : ℕ) : ν n (Set.Iic 0) = 0 := by
  have := L_gt n
  unfold ν
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp; linarith)]
  simp

lemma ν_Iic1 (n : ℕ) : ν n (Set.Iic 1) = ENNReal.ofReal (1 - q n) := by
  have := L_gt n
  unfold ν
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_mem (by simp; norm_num), Set.indicator_of_notMem (by simp; linarith)]
  simp

noncomputable def σ (n : ℕ) : ℝ := (1 - q n) / (4 * q n)

lemma ν_mean (n : ℕ) : ∫ x, x ∂(ν n) = 1 := by
  have hq := q_pos n
  rw [(ν_integral n _).2]
  unfold L
  field_simp
  ring

lemma ν_var (n : ℕ) : ∫ x, (x - 1) ^ 2 ∂(ν n) = σ n := by
  have hq := q_pos n
  rw [(ν_integral n _).2]
  unfold L σ
  field_simp
  ring

lemma σ_eq (n : ℕ) : σ n = (((n : ℝ) + 2) ^ 2 - 1) / 4 := by
  unfold σ q
  have : ((n : ℝ) + 2) ^ 2 ≠ 0 := by positivity
  field_simp
  try ring

lemma σ_tend : Tendsto σ atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) / 4)
  · intro n
    rw [σ_eq]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  · exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)

lemma nq_le (n : ℕ) : (n : ℝ) * q n ≤ 1 / 4 := by
  unfold q
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem disproof : ¬ (type_of% @OMA.S_mo_144068.main) := by
  intro h
  have hT : (fun _ : ℕ => (1 : ℝ)) =o[atTop] σ :=
    Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp σ_tend))
  have hlim := h 1 one_pos σ (fun _ => 1) σ_tend hT ν ν_prob ν_Iic0
    (fun n => ⟨(ν_integral n _).1, ν_mean n⟩) (fun n => ⟨(ν_integral n _).1, ν_var n⟩)
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  simp only [ν_Iic1] at hn
  have hq := q_pos n
  have hq1 := q_lt n
  rw [ENNReal.toReal_ofReal (by linarith)] at hn
  have hb := one_add_mul_le_pow (a := -q n) (by linarith) n
  have := nq_le n
  rw [← sub_eq_add_neg] at hb
  nlinarith

end MO144068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144068.main) := MO144068.disproof
