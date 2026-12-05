import OMAStatements.S_mo_260186
import Mathlib

open Set MeasureTheory OMA.S_mo_260186
private noncomputable def mix (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • .dirac 0 + ENNReal.ofReal (t / 2) • .dirac 1 +
    ENNReal.ofReal (t / 2) • .dirac (-1)

private lemma mix_int (g : ℝ → ℝ) (t : ℝ) : Integrable g (mix t) := by
  unfold mix
  repeat' apply Integrable.add_measure
  all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma mix_eval (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∫ x, g x ∂mix t = (1 - t) * g 0 + t / 2 * g 1 + t / 2 * g (-1) := by
  have hD (x : ℝ) (c : ℝ) : Integrable g (ENNReal.ofReal c • .dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold mix
  rw [integral_add_measure ((hD 0 _).add_measure (hD 1 _)) (hD (-1) _),
    integral_add_measure (hD 0 _) (hD 1 _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht'),
    ENNReal.toReal_ofReal (show 0 ≤ t / 2 by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_260186.main := by
  intro C δ hC hδ
  let t := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have h2 : 0 ≤ t / 2 := by positivity
  let a := Real.sqrt (C / t)
  let f (x : ℝ) := a * x
  let P := Measure.dirac (0 : ℝ)
  have hP : testExpectation P f = 0 := by simp [testExpectation, P, f]
  have hQ : testExpectation (mix t) f = 0 := by
    rw [testExpectation, mix_eval f ht.le ht']; dsimp [f]; ring
  have hprob : IsProbabilityMeasure (mix t) := ⟨by
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h2]
    norm_num [show 1 - t + t / 2 + t / 2 = 1 by ring]⟩
  have htv : probabilityTV P (mix t) < δ := by
    have hne : {r : ℝ | ∃ s : Set ℝ, MeasurableSet s ∧ r = |P.real s - (mix t).real s|}.Nonempty :=
      ⟨0, ∅, .empty, by simp⟩
    refine (csSup_le (a := t) hne ?_).trans_lt
      ((min_le_left (δ / 2) (1 / 2)).trans_lt (by linarith))
    rintro _ ⟨s, _, rfl⟩
    have hm : (mix t).real s = (1 - t) * P.real s + t / 2 * (Measure.dirac 1).real s +
        t / 2 * (Measure.dirac (-1)).real s := by
      rw [mix, measureReal_add_apply ?_ ?_, measureReal_add_apply ?_ ?_]
      · simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]; rfl
      all_goals simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]; finiteness
    rw [hm, abs_le]
    constructor <;> nlinarith [@measureReal_nonneg ℝ _ P s, @measureReal_le_one ℝ _ P _ s,
      @measureReal_nonneg ℝ _ (Measure.dirac 1) s, @measureReal_le_one ℝ _ (Measure.dirac 1) _ s,
      @measureReal_nonneg ℝ _ (Measure.dirac (-1)) s, @measureReal_le_one ℝ _ (Measure.dirac (-1)) _ s]
  refine ⟨P, mix t, f, inferInstance, hprob, continuous_const.mul continuous_id,
    integrable_dirac (by simp), mix_int f t, integrable_dirac (by simp),
    mix_int (fun x => (f x) ^ 2) t, hP.trans hQ.symm, by simp [testVariance, hP, P, f], ?_, htv⟩
  rw [testVariance, hQ, mix_eval _ ht.le ht']
  simp [f, a, Real.sq_sqrt (div_nonneg hC.le ht.le)]
  field_simp <;> ring
