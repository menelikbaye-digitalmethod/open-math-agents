import OMAStatements.S_mo_91971
import Mathlib
open MeasureTheory
open scoped unitInterval
open OMA.S_mo_91971

lemma energy_bounds (f : I × I → ℂ) (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    0 ≤ energy f ∧ energy f ≤ 1 := by
  let μ : Measure (I × I) := (volume : Measure I).prod volume
  have hi : Integrable (fun p => ‖f p‖ ^ 2) μ := by
    apply Integrable.of_bound ((hf.norm.pow_const 2).aestronglyMeasurable) 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f p), hb p]
  constructor
  · exact integral_nonneg fun p => sq_nonneg _
  · change (∫ p, ‖f p‖ ^ 2 ∂μ) ≤ 1
    calc
      _ ≤ ∫ _ : I × I, (1 : ℝ) ∂μ := by
        apply integral_mono hi (integrable_const 1)
        intro p
        nlinarith [norm_nonneg (f p), hb p]
      _ = 1 := by simp [μ]
lemma deficits (f g : I × I → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ p, ‖f p‖ ≤ 1) (hbg : ∀ p, ‖g p‖ ≤ 1)
    (h : energy (compose f g) ≤ energy f * energy g) :
    1 - energy f ≤ 1 - energy (compose f g) ∧
      1 - energy g ≤ 1 - energy (compose f g) := by
  obtain ⟨hf0, hf1⟩ := energy_bounds f hf hbf
  obtain ⟨hg0, hg1⟩ := energy_bounds g hg hbg
  constructor <;> nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hg1),
    mul_nonneg hg0 (sub_nonneg.mpr hf1)]
lemma pointwise_cauchy (u v : I → ℂ) (hu : Measurable u) (hv : Measurable v)
    (hbu : ∀ x, ‖u x‖ ≤ 1) (hbv : ∀ x, ‖v x‖ ≤ 1) :
    ‖∫ z, u z * v z‖ ^ 2 ≤ (∫ z, ‖u z‖ ^ 2) * (∫ z, ‖v z‖ ^ 2) := by
  have ulp : MemLp u (ENNReal.ofReal 2) volume :=
    MemLp.of_bound hu.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbu)
  have vlp : MemLp v (ENNReal.ofReal 2) volume :=
    MemLp.of_bound hv.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbv)
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := volume)
    (p := 2) (q := 2) Real.HolderConjugate.two_two ulp vlp
  have hi : ‖∫ z, u z * v z‖ ≤ ∫ z, ‖u z‖ * ‖v z‖ := by
    simpa [norm_mul] using (norm_integral_le_integral_norm (fun z => u z * v z))
  have ha : 0 ≤ ∫ z, ‖u z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hb : 0 ≤ ∫ z, ‖v z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  norm_num only [Real.rpow_two, one_div] at hh
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  have hs1 := Real.sq_sqrt ha
  have hs2 := Real.sq_sqrt hb
  have hs3 := Real.sqrt_nonneg (∫ z, ‖u z‖ ^ 2)
  have hs4 := Real.sqrt_nonneg (∫ z, ‖v z‖ ^ 2)
  have ht : ‖∫ z, u z * v z‖ ≤ Real.sqrt (∫ z, ‖u z‖ ^ 2) * Real.sqrt (∫ z, ‖v z‖ ^ 2) := hi.trans hh
  calc
    _ ≤ (Real.sqrt (∫ z, ‖u z‖ ^ 2) * Real.sqrt (∫ z, ‖v z‖ ^ 2)) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs3 hs4)).2 ht
    _ = _ := by rw [mul_pow, hs1, hs2]
lemma product_bound (f g : I × I → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ p, ‖f p‖ ≤ 1) (hbg : ∀ p, ‖g p‖ ≤ 1) :
    energy (compose f g) ≤ energy f * energy g := by
  let μ : Measure I := volume
  let A : I → ℝ := fun x => ∫ z, ‖f (x,z)‖ ^ 2 ∂μ
  let B : I → ℝ := fun y => ∫ z, ‖g (z,y)‖ ^ 2 ∂μ
  have hf' : StronglyMeasurable (fun p : I × I => ‖f p‖ ^ 2) := (hf.norm.pow_const 2).stronglyMeasurable
  have hg' : StronglyMeasurable (fun p : I × I => ‖g p‖ ^ 2) := (hg.norm.pow_const 2).stronglyMeasurable
  have hA : StronglyMeasurable A := hf'.integral_prod_right'
  have hB : StronglyMeasurable B := hg'.integral_prod_left'
  have hA0 (x : I) : 0 ≤ A x := integral_nonneg fun z => sq_nonneg _
  have hB0 (y : I) : 0 ≤ B y := integral_nonneg fun z => sq_nonneg _
  have hA1 (x : I) : A x ≤ 1 := by
    calc
      _ ≤ ∫ _ : I, (1 : ℝ) ∂μ := by
        apply integral_mono
        · apply Integrable.of_bound ((hf'.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
          filter_upwards [] with z
          change ‖‖f (x,z)‖ ^ 2‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (f (x,z)), hbf (x,z)]
        · exact integrable_const 1
        · intro z
          nlinarith [norm_nonneg (f (x,z)), hbf (x,z)]
      _ = 1 := by simp [μ]
  have hB1 (y : I) : B y ≤ 1 := by
    calc
      _ ≤ ∫ _ : I, (1 : ℝ) ∂μ := by
        apply integral_mono
        · apply Integrable.of_bound ((hg'.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
          filter_upwards [] with z
          change ‖‖g (z,y)‖ ^ 2‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (g (z,y)), hbg (z,y)]
        · exact integrable_const 1
        · intro z
          nlinarith [norm_nonneg (g (z,y)), hbg (z,y)]
      _ = 1 := by simp [μ]
  have hprod : Integrable (fun p : I × I => A p.1 * B p.2) (μ.prod μ) := by
    apply Integrable.of_bound (((hA.comp_measurable measurable_fst).mul (hB.comp_measurable measurable_snd)).aestronglyMeasurable) 1
    filter_upwards [] with p
    change ‖A p.1 * B p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA0 _) (hB0 _))]
    nlinarith [mul_nonneg (hA0 p.1) (sub_nonneg.mpr (hB1 p.2)), hA1 p.1]
  have hfi : Integrable (fun p : I × I => ‖f p‖ ^ 2) (μ.prod μ) := by
    apply Integrable.of_bound hf'.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f p), hbf p]
  have hgi : Integrable (fun p : I × I => ‖g p‖ ^ 2) (μ.prod μ) := by
    apply Integrable.of_bound hg'.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (g p), hbg p]
  have hfun : StronglyMeasurable (fun p : (I × I) × I => f (p.1.1,p.2) * g (p.2,p.1.2)) :=
    (hf.stronglyMeasurable.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.stronglyMeasurable.comp_measurable (measurable_snd.prodMk measurable_fst.snd))
  have hc : StronglyMeasurable (compose f g) := hfun.integral_prod_right'
  have hcomp : Integrable (fun p => ‖compose f g p‖ ^ 2) (μ.prod μ) := by
    apply Integrable.of_bound ((hc.norm.pow 2).aestronglyMeasurable) 1
    filter_upwards [] with p
    have hs := pointwise_cauchy (fun z => f (p.1,z)) (fun z => g (z,p.2))
      (hf.comp (measurable_const.prodMk measurable_id))
      (hg.comp (measurable_id.prodMk measurable_const))
      (fun z => hbf (p.1,z)) (fun z => hbg (z,p.2))
    change ‖compose f g p‖ ^ 2 ≤ A p.1 * B p.2 at hs
    change ‖‖compose f g p‖ ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (hA0 p.1) (sub_nonneg.mpr (hB1 p.2)), hA1 p.1]
  calc
    energy (compose f g) ≤ ∫ p : I × I, A p.1 * B p.2 ∂(μ.prod μ) := by
      apply integral_mono hcomp hprod
      intro p
      exact pointwise_cauchy (fun z => f (p.1,z)) (fun z => g (z,p.2))
        (hf.comp (measurable_const.prodMk measurable_id))
        (hg.comp (measurable_id.prodMk measurable_const))
        (fun z => hbf (p.1,z)) (fun z => hbg (z,p.2))
    _ = energy f * energy g := by
      rw [integral_prod_mul]
      congr 1
      · exact (integral_prod _ hfi).symm
      · exact (integral_prod_symm _ hgi).symm
theorem OMA.solution : type_of% @OMA.S_mo_91971.main := by
  intro f g hf hg hbf hbg
  have h := product_bound f g hf hg hbf hbg
  exact ⟨h, deficits f g hf hg hbf hbg h⟩