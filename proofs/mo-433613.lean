import OMAStatements.S_mo_433613
import Mathlib

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_433613

private lemma row_leading (z : ℝ × ℝ) (hz : z ≠ 0) : LeadingLine z z := by
  refine ⟨hz, ?_⟩
  intro w
  have hc : (z.1 * w.1 + z.2 * w.2)^2 ≤
      (z.1^2 + z.2^2) * (w.1^2 + w.2^2) := by
    nlinarith [sq_nonneg (z.1 * w.2 - z.2 * w.1)]
  have hn : 0 ≤ z.1^2 + z.2^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ((z.1^2 + z.2^2) * (w.1^2 + w.2^2)) * (z.1^2 + z.2^2) :=
      mul_le_mul_of_nonneg_right hc hn
    _ = _ := by ring

private lemma row_unique (z w : ℝ × ℝ) (hz : z ≠ 0) (hw : LeadingLine z w) :
    ∃ c : ℝ, c ≠ 0 ∧ w = (c * z.1, c * z.2) := by
  have hn : 0 < z.1^2 + z.2^2 := by
    by_contra! h
    have h₁ : z.1 = 0 := by nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by nlinarith [sq_nonneg z.1]
    exact hz (Prod.ext h₁ h₂)
  have h := hw.2 z
  have h' : ((z.1^2 + z.2^2) * (w.1^2 + w.2^2)) * (z.1^2 + z.2^2) ≤
      (z.1 * w.1 + z.2 * w.2)^2 * (z.1^2 + z.2^2) := by
    convert h using 1 <;> ring
  have hc := (mul_le_mul_iff_of_pos_right hn).mp h'
  have hdet : z.1 * w.2 - z.2 * w.1 = 0 := by
    nlinarith [sq_nonneg (z.1 * w.2 - z.2 * w.1)]
  have hex : ∃ c : ℝ, w = (c * z.1, c * z.2) := by
    by_cases h₁ : z.1 = 0
    · have h₂ : z.2 ≠ 0 := fun h₂ => hz (Prod.ext h₁ h₂)
      refine ⟨w.2 / z.2, Prod.ext ?_ ?_⟩
      · have hh : z.2 * w.1 = 0 := by simpa [h₁] using hdet
        simpa [h₁] using (mul_eq_zero.mp hh).resolve_left h₂
      · exact (div_mul_cancel₀ _ h₂).symm
    · refine ⟨w.1 / z.1, Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
      change w.2 = w.1 / z.1 * z.2
      rw [div_mul_eq_mul_div, eq_div_iff h₁]
      linarith
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_, hc⟩
  intro h
  subst c
  exact hw.1 (hc.trans (by ext <;> simp))

theorem OMA.solution : type_of% @OMA.S_mo_433613.main := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have := congrArg Prod.fst h
      norm_num at this
    · intro w
      norm_num
  · exact fun z hz => ⟨row_leading z hz, fun w hw => row_unique z w hz hw⟩
  · intro σ hσ
    let v : NNReal := ⟨σ^2, sq_nonneg σ⟩
    let g := gaussianReal 0 v
    let μ := g.prod g
    have hv : v ≠ 0 := by
      intro h
      have h' : σ^2 = 0 := congrArg (fun x : NNReal => (x : ℝ)) h
      nlinarith
    have : NullSingletonClass g := nullSingletonClass_gaussianReal hv
    let A : Set (ℝ × ℝ) := {z | |z.1| < |z.2|}
    let B : Set (ℝ × ℝ) := {z | |z.2| < |z.1|}
    let T : Set (ℝ × ℝ) := {z | |z.1| = |z.2|}
    have hA : MeasurableSet A := measurableSet_lt measurable_fst.abs measurable_snd.abs
    have hB : MeasurableSet B := measurableSet_lt measurable_snd.abs measurable_fst.abs
    have hT : MeasurableSet T := measurableSet_eq_fun measurable_fst.abs measurable_snd.abs
    have hzero : μ T = 0 := by
      rw [Measure.prod_apply hT]
      have hs : ∀ x : ℝ, g (Prod.mk x ⁻¹' T) = 0 := by
        intro x
        apply measure_mono_null (t := {x} ∪ {-x})
        · intro y hy
          change |x| = |y| at hy
          rcases abs_eq_abs.mp hy.symm with h | h
          · exact Or.inl h
          · exact Or.inr h
        · exact measure_union_null (measure_singleton x) (measure_singleton (-x))
      simp only [hs, lintegral_zero]
    have heq : μ A = μ B := by
      have h := congrArg (fun m : Measure (ℝ × ℝ) => m A)
        (Measure.prod_swap (μ := g) (ν := g))
      rw [Measure.map_apply measurable_swap hA] at h
      exact h.symm
    have hd : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro z ha hb
      change |z.1| < |z.2| at ha
      change |z.2| < |z.1| at hb
      exact lt_asymm ha hb
    have hu : (A ∪ B) ∪ T = univ := by
      ext z
      simp only [mem_union, mem_univ, iff_true]
      rcases lt_trichotomy |z.1| |z.2| with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hdT : Disjoint (A ∪ B) T := by
      apply Set.disjoint_left.mpr
      intro z hab ht
      change |z.1| = |z.2| at ht
      rcases hab with ha | hb
      · exact (ne_of_lt ha) ht
      · exact (ne_of_lt hb) ht.symm
    have hsum : μ A + μ B = 1 := by
      have h := congrArg μ hu
      rw [measure_union hdT hT, measure_union hd hB, hzero, add_zero,
        measure_univ] at h
      exact h
    have hhalf : μ A = (1 / 2 : ENNReal) := by
      apply (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2
      rw [two_mul, heq]
      rw [← heq]
      rw [← heq] at hsum
      exact hsum
    have hevent : {z : ℝ × ℝ | LeadingLine z z ∧ z.1^2 < z.2^2} = A := by
      ext z
      have hs : z.1^2 < z.2^2 ↔ |z.1| < |z.2| := by
        rw [← sq_abs z.1, ← sq_abs z.2]
        exact sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)
      constructor
      · exact fun hz => hs.mp hz.2
      · intro hz
        refine ⟨row_leading z ?_, hs.mpr hz⟩
        intro hz0
        subst z
        norm_num [A] at hz
    change μ _ = _
    rw [hevent]
    exact hhalf
