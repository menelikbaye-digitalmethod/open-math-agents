import OMAStatements.S_mo_285932
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hXm hYm hX01 hY01 hXp hYp hind
  have hexp : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, Z ω = 0 ∨ Z ω = 1) →
      P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / k) → ∫ ω, Z ω ∂P = 1 / k := by
    intro Z hZm hZ01 hZp
    have hZeq : Z = (Z ⁻¹' {1}).indicator 1 := by
      funext ω
      rcases hZ01 ω with h | h <;> simp [Set.indicator, h]
    rw [hZeq, integral_indicator_one (hZm (measurableSet_singleton 1)), measureReal_def, hZp,
      ENNReal.toReal_ofReal (by positivity)]
  have hbdd : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, Z ω = 0 ∨ Z ω = 1) → Integrable Z P := by
    intro Z hZm hZ01
    refine Integrable.of_mem_Icc 0 1 hZm.aemeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rcases hZ01 ω with h | h <;> simp [h]
  have hprod : ∀ i l, ∫ ω, X i ω * Y l ω ∂P = 1 / k * (1 / k) := by
    intro i l
    have hi := hind.indepFun (i := Sum.inl i) (j := Sum.inr l) (by simp)
    simp only [Sum.elim_inl, Sum.elim_inr] at hi
    rw [hi.integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable
      (hYm l).aestronglyMeasurable, hexp _ (hXm i) (hX01 i) (hXp i),
      hexp _ (hYm l) (hY01 l) (hYp l)]
  have hint : ∀ i l, Integrable (fun ω => X i ω * Y l ω) P := by
    intro i l
    refine Integrable.of_mem_Icc 0 1 ((hXm i).mul (hYm l)).aemeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rcases hX01 i ω with h | h <;> rcases hY01 l ω with h' | h' <;> simp [h, h']
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i _))]
  have : ∀ i : ZMod n, ∫ ω, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω ∂P
      = k * (1 / k * (1 / k)) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hint i _)]
    simp [hprod]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
