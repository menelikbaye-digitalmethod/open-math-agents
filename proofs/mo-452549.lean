import OMAStatements.S_mo_452549
import Mathlib

open MeasureTheory Complex Set

namespace ZetaAux

noncomputable def gm (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ ξ in Ici (0:ℝ), cexp (-I * z * ξ) ∂μ

noncomputable def hp (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ ξ in Iio (0:ℝ), cexp (-I * z * ξ) ∂μ

lemma norm_exp_eq (z : ℂ) (ξ : ℝ) : ‖cexp (-I * z * ξ)‖ = Real.exp (z.im * ξ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma contOn_gm (μ : Measure ℝ) [IsFiniteMeasure μ] : ContinuousOn (gm μ) {z | z.im ≤ 0} := by
  apply continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · intro z _
    exact (by fun_prop : Continuous fun ξ : ℝ => cexp (-I * z * ξ)).aestronglyMeasurable
  · intro z hz
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    rw [norm_exp_eq]
    simp only [mem_ofPred_eq] at hz
    simp only [mem_Ici] at hξ
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · exact integrable_const 1
  · exact Filter.Eventually.of_forall fun ξ =>
      (by fun_prop : Continuous fun z : ℂ => cexp (-I * z * ξ)).continuousOn

lemma contOn_hp (μ : Measure ℝ) [IsFiniteMeasure μ] : ContinuousOn (hp μ) {z | 0 ≤ z.im} := by
  apply continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · intro z _
    exact (by fun_prop : Continuous fun ξ : ℝ => cexp (-I * z * ξ)).aestronglyMeasurable
  · intro z hz
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    rw [norm_exp_eq]
    simp only [mem_ofPred_eq] at hz
    simp only [mem_Iio] at hξ
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · exact integrable_const 1
  · exact Filter.Eventually.of_forall fun ξ =>
      (by fun_prop : Continuous fun z : ℂ => cexp (-I * z * ξ)).continuousOn

lemma diff_gm (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (gm μ) {z | z.im < 0} := by
  have hset : Iio (0:ℝ) ⊆
      interior (ProbabilityTheory.integrableExpSet id (μ.restrict (Ici 0))) := by
    rw [isOpen_Iio.subset_interior_iff]
    intro t ht
    simp only [ProbabilityTheory.integrableExpSet, mem_ofPred_eq, id]
    refine Integrable.mono' (integrable_const (1:ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [mem_Ici] at hξ
    simp only [mem_Iio] at ht
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : DifferentiableOn ℂ (ProbabilityTheory.complexMGF id (μ.restrict (Ici 0)))
      {w | w.re < 0} :=
    ProbabilityTheory.differentiableOn_complexMGF.mono fun w hw => hset hw
  have h2 : DifferentiableOn ℂ (fun z : ℂ => -I * z) {z | z.im < 0} := by fun_prop
  have h3 := h1.comp h2 (fun z hz => by simpa using hz)
  refine h3.congr fun z _ => ?_
  simp [gm, ProbabilityTheory.complexMGF, Function.comp]

lemma diff_hp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (hp μ) {z | 0 < z.im} := by
  have hset : Ioi (0:ℝ) ⊆
      interior (ProbabilityTheory.integrableExpSet id (μ.restrict (Iio 0))) := by
    rw [isOpen_Ioi.subset_interior_iff]
    intro t ht
    simp only [ProbabilityTheory.integrableExpSet, mem_ofPred_eq, id]
    refine Integrable.mono' (integrable_const (1:ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [mem_Iio] at hξ
    simp only [mem_Ioi] at ht
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : DifferentiableOn ℂ (ProbabilityTheory.complexMGF id (μ.restrict (Iio 0)))
      {w | 0 < w.re} :=
    ProbabilityTheory.differentiableOn_complexMGF.mono fun w hw => hset hw
  have h2 : DifferentiableOn ℂ (fun z : ℂ => -I * z) {z | 0 < z.im} := by fun_prop
  have h3 := h1.comp h2 (fun z hz => by simpa using hz)
  refine h3.congr fun z _ => ?_
  simp [hp, ProbabilityTheory.complexMGF, Function.comp]

/-- Continuous on `ℂ` and holomorphic off the real axis implies entire. -/
lemma entire_of_off_real (G : ℂ → ℂ) (hc : Continuous G)
    (hd : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z) : Differentiable ℂ G := by
  have hrect : ∀ z w : ℂ, (∫ x : ℝ in z.re..w.re, G (x + z.im * I)) -
      (∫ x : ℝ in z.re..w.re, G (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, G (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, G (z.re + y * I)) = 0 := by
    intro z w
    have hsplit : ∀ a b : ℂ, b.im = 0 →
        (∫ x : ℝ in a.re..b.re, G (x + a.im * I)) -
        (∫ x : ℝ in a.re..b.re, G (x + b.im * I)) +
        I • (∫ y : ℝ in a.im..b.im, G (b.re + y * I)) -
        I • (∫ y : ℝ in a.im..b.im, G (a.re + y * I)) = 0 := by
      intro a b hb
      apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      · exact hc.continuousOn
      · intro u hu
        refine (hd u ?_).differentiableWithinAt
        have := hu.2
        simp only [mem_preimage, mem_Ioo, hb] at this
        intro h0
        rw [h0] at this
        rcases le_total a.im 0 with h | h
        · simp [h] at this
        · simp [h] at this
    have hsplit' : ∀ a b : ℂ, a.im = 0 →
        (∫ x : ℝ in a.re..b.re, G (x + a.im * I)) -
        (∫ x : ℝ in a.re..b.re, G (x + b.im * I)) +
        I • (∫ y : ℝ in a.im..b.im, G (b.re + y * I)) -
        I • (∫ y : ℝ in a.im..b.im, G (a.re + y * I)) = 0 := by
      intro a b ha
      apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      · exact hc.continuousOn
      · intro u hu
        refine (hd u ?_).differentiableWithinAt
        have := hu.2
        simp only [mem_preimage, mem_Ioo, ha] at this
        intro h0
        rw [h0] at this
        rcases le_total b.im 0 with h | h
        · simp [h] at this
        · simp [h] at this
    have e1 := hsplit z ⟨w.re, 0⟩ rfl
    have e2 := hsplit' ⟨z.re, 0⟩ w rfl
    simp only at e1 e2
    have i1 : ∀ c : ℝ, ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => G (c + y * I))
        MeasureSpace.volume a b := fun c a b =>
      (hc.comp (by fun_prop)).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 w.re z.im 0) (i1 w.re 0 w.im),
      ← intervalIntegral.integral_add_adjacent_intervals (i1 z.re z.im 0) (i1 z.re 0 w.im)]
    simp only [ofReal_zero, zero_mul, add_zero] at e1 e2 ⊢
    rw [smul_add, smul_add]
    linear_combination e1 + e2
  have hcons : IsConservativeOn G univ := by
    intro z w _
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    exact hrect z w
  have hex := hcons.isExactOn_univ hc
  have := hex.differentiableOn isOpen_univ
  exact differentiableOn_univ.mp this

theorem result : ∀ (μ : MeasureTheory.Measure ℝ), MeasureTheory.IsFiniteMeasure μ →
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ x : ℝ, f x = ∫ ξ, Complex.exp (-Complex.I * x * ξ) ∂μ) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ x : ℝ, g x = ∫ ξ in Set.Ici (0:ℝ), Complex.exp (-Complex.I * x * ξ) ∂μ := by
  intro μ hμ f hf hfx
  classical
  let G : ℂ → ℂ := fun z => if z.im ≤ 0 then gm μ z else f z - hp μ z
  have hagree : ∀ z : ℂ, z.im = 0 → gm μ z = f z - hp μ z := by
    intro z hz
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
    rw [eq_sub_iff_add_eq, hz', hfx z.re, gm, hp, ← Set.compl_Ici]
    apply integral_add_compl measurableSet_Ici
    refine Integrable.mono' (integrable_const (1:ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_exp_eq]
    simp
  have hGc : Continuous G := by
    apply continuous_if_le Complex.continuous_im continuous_const
    · exact contOn_gm μ
    · exact (hf.continuous.continuousOn).sub (contOn_hp μ)
    · intro z hz
      exact hagree z hz
  have hGd : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      have hdz : DifferentiableAt ℂ (gm μ) z :=
        (diff_gm μ z h).differentiableAt (hopen.mem_nhds h)
      refine hdz.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h] with u hu
      simp [G, hu.le]
    · have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hdz : DifferentiableAt ℂ (fun u => f u - hp μ u) z :=
        (hf z).sub ((diff_hp μ z h).differentiableAt (hopen.mem_nhds h))
      refine hdz.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h] with u hu
      simp [G, not_le.mpr hu]
  refine ⟨G, entire_of_off_real G hGc hGd, fun x => ?_⟩
  simp [G, gm]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_452549.main := by
  intro μ hμ f hf hfx
  exact ZetaAux.result μ hμ f hf hfx
