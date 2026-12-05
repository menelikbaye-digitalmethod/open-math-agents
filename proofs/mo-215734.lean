import OMAStatements.S_mo_215734
import Mathlib

namespace OMA.P_mo_215734

open MeasureTheory

/-- The law `7/16 δ_0 + 9/16 δ_(4/3)`: `E[X^2] = 9/16 * 16/9 = 1` and `X^2 ≤ 2`, but a sum of
two values of `X^2` lies in `{0, 16/9, 32/9}` and is never `2`. -/
noncomputable def P0 : Measure ℝ :=
  ((7 : ENNReal) / 16) • Measure.dirac (0 : ℝ) + ((9 : ENNReal) / 16) • Measure.dirac (4 / 3 : ℝ)

lemma P0_univ : P0 Set.univ = 1 := by
  simp only [P0, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same, show (7 : ENNReal) + 9 = 16 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

lemma P0_compl : P0 ({0, 4 / 3} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet (({0, 4 / 3} : Set ℝ)ᶜ) := (Set.toFinite _).measurableSet.compl
  simp [P0, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm]

lemma P0_int : ∫ x, x ^ 2 ∂P0 = 1 := by
  unfold P0
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp only [ENNReal.toReal_div]
    norm_num
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))

end OMA.P_mo_215734

open MeasureTheory OMA.P_mo_215734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215734.main) := by
  intro h
  have : IsProbabilityMeasure P0 := ⟨P0_univ⟩
  have hae : ∀ᵐ x ∂P0, x ^ 2 ≤ ((2 : ℕ) : ℝ) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) P0_compl
    simp only [Set.mem_ofPred_eq] at hx
    rintro (rfl | rfl) <;> norm_num at hx
  obtain ⟨Ω, mΩ, μ, hμ, X, hXm, hXP, hsum⟩ := h 2 (by norm_num) P0 inferInstance P0_int hae
  have hm : MeasurableSet (({0, 4 / 3} : Set ℝ)ᶜ) := (Set.toFinite _).measurableSet.compl
  have hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ ({0, 4 / 3} : Set ℝ) := by
    intro i
    rw [ae_iff]
    have := Measure.map_apply (hXm i) hm (μ := μ)
    rw [hXP i, P0_compl] at this
    exact this.symm
  have hall : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hX 0, hX 1, hsum] with ω h0 h1 hs
    simp only [Fin.sum_univ_two] at hs
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      · rw [h0, h1] at hs
        norm_num at hs
  obtain ⟨ω, hω⟩ := hall.exists
  exact hω
