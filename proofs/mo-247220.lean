import OMAStatements.S_mo_247220
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_247220

private lemma levy_le_one (μ ν : Measure ℝ) : levy μ ν ≤ 1 := by
  apply sSup_le
  rintro _ ⟨w, ⟨hw, _, x, y, h⟩, rfl⟩
  obtain ⟨hl, hu⟩ := h (x+w/2) (by constructor <;> linarith)
  have h0 := le_trans (le_min (cdf_nonneg μ _) (cdf_nonneg ν _)) hl
  have h1 := le_trans hu (max_le (cdf_le_one μ _) (cdf_le_one ν _))
  simpa using ENNReal.ofReal_le_ofReal (show w ≤ 1 by linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247220.main) := by
  intro h
  let μ := Measure.dirac (0 : ℝ)
  let ν := Measure.dirac (4 : ℝ)
  have hr : rectangle μ ν 3 1 := by
    refine ⟨by norm_num, by norm_num, 0, 0, ?_⟩
    intro t ht
    have h₀ : (0 : ℝ) ∈ Set.Iic t := ht.1.le
    have h₄ : (4 : ℝ) ∉ Set.Iic t := by
      obtain ⟨_, ht'⟩ := ht
      change ¬ 4 ≤ t
      linarith
    simp [μ, ν, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      h₀, h₄]
  have hl : ENNReal.ofReal 3 * ENNReal.ofReal 1 ≤ area μ ν := le_sSup ⟨3,1,hr,rfl⟩
  have := hl.trans ((h μ ν).1.trans (levy_le_one μ ν))
  norm_num at this
